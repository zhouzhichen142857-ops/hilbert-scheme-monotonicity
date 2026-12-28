import Hilbert.Plane
set_option maxHeartbeats 70000
noncomputable section
namespace Hilbert
open Module MvPolynomial
variable {I : Ideal R}
namespace Sec
variable (s : Sec I)

def value (p : R) : Param I →ₗ[ℂ] A I where
  toFun u := s.extend u p
  map_add' u v := s.ext_add u v p
  map_smul' c u := s.ext_smul c u p

def delta (i : Fin 3) : Param I →ₗ[ℂ] E (A I) where
  toFun u := s.defect u i
  map_add' u v := by
    apply LinearMap.ext
    intro a
    simp only [LinearMap.add_apply, s.def_eq, s.ext_add, mul_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' c u := by
    apply LinearMap.ext
    intro a
    simp only [RingHom.id_apply, LinearMap.smul_apply, s.def_eq, s.ext_smul,
      smul_sub, mul_smul_comm]

theorem zero_param (u : Param I) (hone : s.extend u 1 = 0)
    (hd : ∀ i : Fin 3, s.defect u i = 0) : u = 0 := by
  have he (p : R) : s.extend u p = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show (C c : R) = c • (1:R) by rw [smul_eq_C_mul, mul_one],
        map_smul, hone, smul_zero]
    | add _ _ h k => rw [map_add, h, k, add_zero]
    | mul_X p i hp => rw [mul_comm, s.rule, hd i, hp, mul_zero, add_zero]; rfl
  have h₁ : u.1 = 0 := by
    apply LinearMap.ext
    intro b
    rw [← s.onIdeal, he]; rfl
  refine Prod.ext h₁ ?_
  apply LinearMap.ext
  intro a
  obtain ⟨p,rfl⟩ := q_surj I a
  specialize he p
  change u.1 (s.retraction p) + u.2 (q I p) = 0 at he
  rwa [h₁, LinearMap.zero_apply, zero_add] at he

theorem delta_x (hx : X (0 : Fin 3) ∈ I) (u : Param I) (h : s.extend u (X 0) = 0) :
    s.defect u 0 = 0 := by
  let x : I := ⟨X 0, hx⟩
  have h' : u.1 x = 0 := (s.onIdeal u x).symm.trans h
  apply LinearMap.ext
  intro a
  rw [s.def_eq, (q_eq I _).mpr hx, zero_mul, sub_zero, mul_comm]
  change s.extend u ((s.s a • x : I).val) = 0
  rw [s.onIdeal, map_smul u.1, h', smul_zero]

def encode : Param I →ₗ[ℂ] (A I × A I) × LinearMap.ker (diff (mult I 1) (mult I 2)) :=
  ((s.value 1).prod (s.value (X 0))).prod
    (((s.delta 1).prod (s.delta 2)).codRestrict _ s.compatible)

theorem encode_inj (hx : X (0 : Fin 3) ∈ I) : Function.Injective s.encode := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  have h1 : s.extend u 1 = 0 := congrArg (fun v => v.1.1) h
  have hx0 : s.extend u (X 0) = 0 := congrArg (fun v => v.1.2) h
  have hy : s.defect u 1 = 0 := congrArg (fun v => v.2.val.1) h
  have hz : s.defect u 2 = 0 := congrArg (fun v => v.2.val.2) h
  apply s.zero_param u h1
  intro i
  fin_cases i
  · exact s.delta_x hx u hx0
  · exact hy
  · exact hz
end Sec

theorem hasSec (I : Ideal R) : Nonempty (Sec I) := by
  obtain ⟨s,h⟩ := LinearMap.exists_rightInverse_of_surjective (q I).toLinearMap
    (LinearMap.range_eq_top.mpr (q_surj I))
  exact ⟨s, fun a => DFunLike.congr_fun h a⟩

theorem finiteT (I : Ideal R) [FiniteDimensional ℂ (A I)] :
    FiniteDimensional ℂ (Tangent I) := by
  obtain ⟨s⟩ := hasSec I
  let g : Sec.Param I →ₗ[ℂ] A I × (Fin 3 → E (A I)) :=
    (s.value 1).prod (LinearMap.pi s.delta)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    exact s.zero_param u (congrArg Prod.fst h) (fun i => congrArg (fun v => v.2 i) h)
  let t := LinearMap.inl ℂ (Tangent I) (E (A I))
  exact Module.Finite.of_injective (g.comp t)
    (hg.comp (fun _ _ he => congrArg Prod.fst he))

theorem plane_bound (I : Ideal R) [FiniteDimensional ℂ (A I)] (hx : X (0 : Fin 3) ∈ I) :
    T I ≤ 3 * finrank ℂ (A I) := by
  obtain ⟨s⟩ := hasSec I
  letI := finiteT I
  have h := LinearMap.finrank_le_finrank_of_injective (s.encode_inj hx)
  unfold Sec.Param at h
  rw [finrank_prod, finrank_prod, finrank_prod] at h
  have hd := diff_bound (mult I 1) (mult I 2) 1 (cyclic I hx)
  unfold T
  omega
end Hilbert
