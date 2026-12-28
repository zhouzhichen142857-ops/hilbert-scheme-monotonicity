import Hilbert.Width
/-! Uniform bound via evaluation of the plane commutant. -/
noncomputable section
namespace Hilbert
open Module MvPolynomial
variable {I : Ideal R} {m l : ℕ}

theorem detect (hi : InClass m l I) (F : PlaneEnd I)
    (h : ∀ i : Fin m, F.val (q I ((X 0)^i.val)) = 0) : F = 0 := by
  have hx (k : ℕ) : F.val (q I ((X 0)^k)) = 0 := by
    by_cases hk : k < m
    · exact h ⟨k,hk⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    rw [pow_add, map_mul (q I), (q_eq I _).mpr hi.power,zero_mul,map_zero]
  have hh (p : R) (k : ℕ) : F.val (q I ((X 0)^k * p)) = 0 := by
    induction p using MvPolynomial.induction_on generalizing k with
    | C c => rw [mul_comm, C_mul',map_smul,map_smul,hx,smul_zero]
    | add p r hp hr => rw [mul_add,map_add,map_add,hp,hr,add_zero]
    | mul_X p i hp =>
      obtain ⟨hy,hz⟩ := (central_iff _ _ _).mp F.property
      rw [← mul_assoc, mul_comm _ (X i)]
      fin_cases i
      · change F.val (q I (X 0 * ((X 0)^k * p))) = 0
        rw [← mul_assoc, ← pow_succ']
        exact hp _
      · rw [map_mul (q I)]
        change (F.val * mult I 1) (q I ((X 0)^k*p)) = 0
        rw [hy,Module.End.mul_apply,hp,map_zero]
      · rw [map_mul (q I)]
        change (F.val * mult I 2) (q I ((X 0)^k*p)) = 0
        rw [hz,Module.End.mul_apply,hp,map_zero]
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  obtain ⟨p,rfl⟩ := q_surj I a
  simpa only [pow_zero,one_mul] using hh p 0

def lowTerms (hi : InClass m l I) (i : Fin m) : A I →ₗ[ℂ] (↥(simplex i.val) → ℂ) :=
  (I.restrictScalars ℂ).liftQ (projection (simplex i.val)) (by
    intro p hp
    apply (proj_zero p).mpr
    intro a ha hs
    rw [mem_simplex] at hs
    exact hi.least _ (hs.trans i.isLt) (pure_of_mem hi _ _ _ (by
      rw [exp_eq]
      exact hi.monomial p hp _ ha)))

theorem lowTerms_surj (hi : InClass m l I) (i : Fin m) :
    Function.Surjective (lowTerms hi i) := by
  intro f
  obtain ⟨p,hp⟩ := proj_surj (simplex i.val) f
  exact ⟨q I p,hp⟩

theorem lowTerms_zero (hi : InClass m l I) (i : Fin m) (F : PlaneEnd I) :
    lowTerms hi i (F.val (q I ((X 0)^i.val))) = 0 := by
  obtain ⟨p,hp⟩ := q_surj I (F.val (q I ((X 0)^i.val)))
  rw [← hp]
  exact vanishing hi F i p hp

def restrictPlane (hi : InClass m l I) :
    PlaneEnd I →ₗ[ℂ] ((i : Fin m) → LinearMap.ker (lowTerms hi i)) where
  toFun F i := ⟨F.val (q I ((X 0)^i.val)),lowTerms_zero hi i F⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def penalty (m : ℕ) := ∑ i : Fin m, (simplex i.val).card

theorem plane_penalty (hi : InClass m l I) :
    finrank ℂ (PlaneEnd I) + penalty m ≤ m*l := by
  letI := hi.finite
  have hinj : Function.Injective (restrictPlane hi) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F hF
    exact detect hi F (fun i => congrArg Subtype.val (congrFun hF i))
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi_fintype] at h
  refine (Nat.add_le_add_right h (penalty m)).trans ?_
  unfold penalty
  rw [← Finset.sum_add_distrib]
  have hk (i : Fin m) : finrank ℂ (LinearMap.ker (lowTerms hi i)) + (simplex i.val).card = l := by
    have hr := (lowTerms hi i).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (lowTerms_surj hi i),finrank_top,finrank_pi,
      Fintype.card_coe,hi.length,add_comm] at hr
    exact hr
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_refl]

theorem penalty_formula (m : ℕ) : 24*penalty m + m*(m+1)*(m+2) = m*m*(m+1)*(m+2) := by
  unfold penalty
  rw [Fin.sum_univ_eq_sum_range (fun i => (simplex i).card)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hc := count_simplex m
    linarith

theorem uniform_upper (hi : InClass m l I) : T I + 2*penalty m ≤ (2*m+1)*l := by
  letI := hi.finite
  have h := tangent_central I
  rw [hi.length] at h
  have b := plane_penalty hi
  rw [add_mul, mul_assoc, one_mul]
  omega
end Hilbert
