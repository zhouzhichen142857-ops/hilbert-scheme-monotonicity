import Hilbert.Borel

/-! Arbitrary socle values on minimal monomial generators are independent
tangent parameters. Neither list is required to be exhaustive. -/
noncomputable section
namespace Hilbert
open Module MvPolynomial
variable {U : Finset Exp} {G S : Type} [Fintype G] [Fintype S]
variable {m l : ℕ}

theorem socle_bound (hu : Borel m l U) (g : G → Exp) (s : S → Exp)
    (ig : Function.Injective g) (isoc : Function.Injective s)
    (gen : ∀ j, g j ∉ U)
    (minimal : ∀ j a i, g j = a + e i → a ∈ U)
    (inside : ∀ b, s b ∈ U) (top : ∀ b i, s b + e i ∉ U) :
    Fintype.card G * Fintype.card S ≤ T (outside U) := by
  classical
  let I := outside U
  letI := hu.ideal.finite
  letI := finiteT I
  let member (j : G) : I := ⟨mon (g j),(outside_mon hu.down _).mpr (gen j)⟩
  let ev : Tangent I →ₗ[ℂ] (G × S → ℂ) := {
    toFun := fun t b => coordinates hu.down (t (member b.1)) ⟨s b.2,inside b.2⟩
    map_add' := by intro f t; funext b; simp
    map_smul' := by intro c f; funext b; simp }
  have hs : Function.Surjective ev := by
    intro f
    let u (b : S) := q I (mon (s b))
    let v (j : G) := ∑ b : S, f (j,b) • u b
    let w := Function.extend g v (fun _ => (0 : A I))
    have hw (j : G) : w (g j) = v j := ig.extend_apply _ _ j
    have kill (i : Fin 3) (b : S) : q I (X i) * u b = 0 := by
      unfold u
      rw [← map_mul (q I),q_eq,mul_comm]
      have he : mon (s b + e i) = mon (s b) * X i := by
        rw [mon,e,monomial_add_single,pow_one]
      rw [← he]
      exact (outside_mon hu.down _).mpr (top b i)
    have hw' (a : Exp) (ha : mon a ∈ I) (i : Fin 3) :
        w (a + e i) = q I (X i) * w a := by
      have h : ¬∃ j, g j = a + e i := fun ⟨j,hj⟩ =>
        (outside_mon hu.down a).mp ha (minimal j a i hj)
      have h0 : w (a + e i) = 0 := Function.extend_apply' _ _ _ h
      rw [h0]
      by_cases hv : ∃ j, g j = a
      · obtain ⟨j,rfl⟩ := hv
        rw [hw]
        unfold v
        rw [Finset.mul_sum]
        simp only [mul_smul_comm,kill,smul_zero,Finset.sum_const_zero]
      · have he : w a = 0 := Function.extend_apply' _ _ _ hv
        rw [he,mul_zero]
    let t := toTangent w hu.ideal.monomial hw'
    refine ⟨t, ?_⟩
    funext b
    have ht (j : G) : t (member j) = v j :=
      (tangent_mon w hu.ideal.monomial hw' (g j) (member j).property).trans (hw j)
    have hc (a b : S) : coordinates hu.down (u a) ⟨s b,inside b⟩ =
        if a = b then 1 else 0 := by
      change coeff (s b) (monomial (s a) 1) = _
      simp [coeff_monomial,isoc.eq_iff]
    change coordinates hu.down (t (member b.1)) ⟨s b.2,inside b.2⟩ = f b
    rw [ht]
    simp [v,map_sum, Finset.sum_apply,hc]
  have h := ev.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_prod] at h
  exact h
end Hilbert
