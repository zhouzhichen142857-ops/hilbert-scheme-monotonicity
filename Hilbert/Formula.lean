import Hilbert.Operators

/-! For every finite quotient, tangent dimension plus l² equals l plus the
nullity of the linearized commutation equations. -/
noncomputable section
namespace Hilbert
open Module MvPolynomial
variable {I : Ideal R}
namespace Sec
variable (s : Sec I)

def code : Param I →ₗ[ℂ] A I × Solutions I :=
  (s.value 1).prod ((LinearMap.pi s.delta).codRestrict _ (fun u =>
    (solution_iff _).mpr (fun i j => LinearMap.mem_ker.mp (s.compatible_pair u i j))))

theorem code_inj : Function.Injective s.code := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  exact s.zero_param u (congrArg Prod.fst h) (fun i => congrArg (fun v => v.2.val i) h)

theorem recover (ψ : R →ₗ[ℂ] A I) (D : Triple I)
    (hd : ∀ (i : Fin 3) (p : R), ψ (X i * p) = D i (q I p) + q I (X i) * ψ p)
    (r p : R) (hp : p ∈ I) : ψ (r * p) = q I r * ψ p := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [← smul_eq_C_mul, map_smul, show (C c : R) = c • (1:R) by rw [smul_eq_C_mul,mul_one],
      map_smul, map_one, smul_mul_assoc, one_mul]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | mul_X r i hr =>
    rw [mul_comm r, mul_assoc, hd, (q_eq I _).mpr (I.mul_mem_left r hp),
      map_zero, zero_add, hr, map_mul (q I), mul_assoc]

theorem code_surj : Function.Surjective s.code := by
  rintro ⟨a,D⟩
  obtain ⟨ψ,h1,hd⟩ := integrate D a
  let t : Tangent I := {
    toFun := fun p => ψ p.val
    map_add' := fun p r => map_add ψ p.val r.val
    map_smul' := fun r p => recover ψ D.val hd r p.val p.property }
  let u : Param I := (t,ψ.comp s.s)
  have he (p : R) : s.extend u p = ψ p := by
    change ψ (p - s.s (q I p)) + ψ (s.s (q I p)) = ψ p
    rw [map_sub, sub_add_cancel]
  refine ⟨u, Prod.ext ((he 1).trans h1) ?_⟩
  apply Subtype.ext
  funext i
  apply LinearMap.ext
  intro b
  change s.defect u i b = D.val i b
  rw [s.def_eq, he, he, hd, s.sec, add_sub_cancel_right]
end Sec

theorem tangent_formula (I : Ideal R) [FiniteDimensional ℂ (A I)] :
    T I + finrank ℂ (A I) * finrank ℂ (A I) = finrank ℂ (A I) + finrank ℂ (Solutions I) := by
  obtain ⟨s⟩ := hasSec I
  letI := finiteT I
  have h := (LinearEquiv.ofBijective s.code ⟨s.code_inj,s.code_surj⟩).finrank_eq
  unfold Sec.Param E Module.End at h
  rw [finrank_prod, finrank_prod, finrank_linearMap ℂ ℂ (A I) (A I)] at h
  exact h

theorem rank_comparison {m k l : ℕ} {J : Ideal R} (hi : InClass m l I) (hj : InClass k l J) :
    T I < T J ↔ finrank ℂ (LinearMap.range (equations J)) <
      finrank ℂ (LinearMap.range (equations I)) := by
  letI := hi.finite
  letI := hj.finite
  have h₁ := tangent_formula I
  have h₂ := tangent_formula J
  have h₃ := (equations I).finrank_range_add_finrank_ker
  have h₄ := (equations J).finrank_range_add_finrank_ker
  unfold Solutions at h₁ h₂
  rw [hi.length] at h₁
  rw [hj.length] at h₂
  have ht {r : ℕ} {K : Ideal R} (h : InClass r l K) :
      finrank ℂ (Triple K) = 3*(l*l) := by
    letI := h.finite
    unfold Triple E Module.End
    rw [finrank_pi_fintype]
    simp [finrank_linearMap ℂ ℂ (A K) (A K), h.length]
  rw [ht hi] at h₃
  rw [ht hj] at h₄
  omega

def RankStep (m l : ℕ) : Prop :=
  ∀ I : Ideal R, InClass m l I → ∃ J : Ideal R, InClass (m+1) l J ∧
    finrank ℂ (LinearMap.range (equations J)) < finrank ℂ (LinearMap.range (equations I))

theorem step_iff_rank (m l : ℕ) : Step m l ↔ RankStep m l := by
  constructor
  · intro h I hi
    obtain ⟨J,hj,hlt⟩ := h I hi
    exact ⟨J,hj,(rank_comparison hi hj).mp hlt⟩
  · intro h I hi
    obtain ⟨J,hj,hlt⟩ := h I hi
    exact ⟨J,hj,(rank_comparison hi hj).mpr hlt⟩
end Hilbert
