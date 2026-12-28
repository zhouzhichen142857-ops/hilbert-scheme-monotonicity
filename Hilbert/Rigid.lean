import Hilbert.Sharp

/-! Equality in the plane centralizer bound forces a complete slab. -/
noncomputable section
namespace Hilbert
open Module MvPolynomial Hook
variable {I : Ideal R} {m l : ℕ}

theorem full_plane (hi : InClass m l I)
    (ht : (2*m+1)*l < T I + 2*penalty m + 2) :
    Function.Surjective (restrictPlane hi) := by
  letI := hi.finite
  have hinj : Function.Injective (restrictPlane hi) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F hF
    exact detect hi F (fun i => congrArg Subtype.val (congrFun hF i))
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
  have h₁ := tangent_central I
  rw [hi.length] at h₁
  have h₂ := plane_penalty hi
  have h₃ : finrank ℂ ((i : Fin m) → LinearMap.ker (lowTerms hi i)) + penalty m = m*l := by
    rw [finrank_pi_fintype,penalty,← Finset.sum_add_distrib]
    have hk (i : Fin m) : finrank ℂ (LinearMap.ker (lowTerms hi i)) + (simplex i.val).card = l := by
      have hr := (lowTerms hi i).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (lowTerms_surj hi i),finrank_top,finrank_pi,
        Fintype.card_coe,hi.length,add_comm] at hr
      exact hr
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [add_mul, mul_assoc, one_mul] at ht
  omega

theorem all_z (hi : InClass m l I) (hf : Function.Surjective (restrictPlane hi))
    (i : Fin m) : ∃ F : PlaneEnd I, F.val (q I ((X 0)^i.val)) = q I ((X 2)^i.val) := by
  have h (j : Fin m) : lowTerms hi j (q I ((X 2)^j.val)) = 0 := by
    change projection (simplex j.val) ((X 2)^j.val) = 0
    apply (proj_zero _).mpr
    intro a ha
    rw [X_pow_eq_monomial,support_monomial] at ha
    simp at ha
    subst a
    simp [mem_simplex]
  obtain ⟨F,hF⟩ := hf (fun j => ⟨_,h j⟩)
  exact ⟨F,congrArg Subtype.val (congrFun hF i)⟩

theorem z_commute (F : PlaneEnd I) (w : ℕ) (a : A I) :
    F.val (q I ((X 2)^w) * a) = q I ((X 2)^w) * F.val a := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ',map_mul (q I),mul_assoc,mul_assoc]
    have hc := ((central_iff _ _ _).mp F.property).2
    have hh (b : A I) : F.val (q I (X 2) * b) = q I (X 2) * F.val b :=
      DFunLike.congr_fun hc b
    rw [hh,ih]

theorem as_zyx (i y z : ℕ) :
    mon (exp3 i y z) = (X 2:R)^z * ((X 1)^y * (X 0)^i) := by
  have h : exp3 i y z = exp3 i y 0 + Finsupp.single 2 z := by
    ext j
    fin_cases j <;> simp
  rw [h,mon,monomial_add_single,← mon,as_xy,mul_comm _ ((X 2)^z),mul_comm ((X 0)^i)]

theorem x_to_z (hi : InClass m l I) (hf : Function.Surjective (restrictPlane hi))
    {i y z : ℕ} (h : i < m) (ha : mon (exp3 i y z) ∈ I) :
    mon (exp3 0 y (z+i)) ∈ I := by
  obtain ⟨F,hF⟩ := all_z hi hf ⟨i,h⟩
  change F.val (q I ((X 0)^i)) = q I ((X 2)^i) at hF
  have he := congrArg F.val ((q_eq I _).mpr ha)
  rw [as_zyx,map_mul (q I),map_mul (q I),z_commute,commute_pow,hF,map_zero] at he
  apply (q_eq I _).mp
  rw [as_zyx,pow_zero,mul_one,pow_add,map_mul (q I),map_mul (q I),mul_assoc,
    mul_comm (q I ((X 2)^i))]
  exact he

theorem y_to_z (hi : InClass m l I) (hf : Function.Surjective (restrictPlane hi))
    (hm : 2 ≤ m) {y z : ℕ} (ha : mon (exp3 0 y z) ∈ I) :
    mon (exp3 0 0 (z+y)) ∈ I := by
  induction y generalizing z with
  | zero => exact ha
  | succ y ih =>
    rw [← exp_add_y] at ha
    have h := hi.stable _ 0 1 (by decide) ha
    rw [exp_add_x] at h
    have hh := x_to_z hi hf (by omega : 0+1 < m) h
    rw [show z+(y+1) = z+1+y by omega]
    exact ih hh

theorem from_z (hi : InClass m l I) (i y z : ℕ)
    (ha : mon (exp3 0 0 (z+i+y)) ∈ I) :
    mon (exp3 i y z) ∈ I := by
  induction y generalizing z with
  | succ y ih =>
    rw [show z+i+(y+1) = z+1+i+y by omega] at ha
    have h := ih (z+1) ha
    rw [← exp_add_z] at h
    rw [← exp_add_y]
    exact hi.stable _ 1 2 (by decide) h
  | zero =>
    induction i generalizing z with
    | zero => exact ha
    | succ i ih =>
      rw [show z+(i+1)+0 = z+1+i+0 by omega] at ha
      have h := ih (z+1) ha
      rw [← exp_add_z] at h
      rw [← exp_add_x]
      exact hi.stable _ 0 2 (by decide) h
end Hilbert
