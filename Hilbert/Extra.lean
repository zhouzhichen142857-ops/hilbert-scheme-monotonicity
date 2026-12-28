import Hilbert.Sharp

/-! Arbitrary socle values on minimal monomial generators are independent
tangent parameters. Neither list is required to be exhaustive. -/
noncomputable section
namespace Hilbert
open Module MvPolynomial
variable {U : Finset Exp} {G S : Type} [Fintype G] [Fintype S]
variable {m l : ℕ}

variable {D : Type} [Fintype D]
def row (hu : Borel m l U) (a b : D → Exp)
    (ha : ∀ j, a j ∉ U) (hb : ∀ j, b j ∈ U) : Tangent (outside U) →ₗ[ℂ] (D → ℂ) where
  toFun := fun t j => coordinates hu.down
    (t ⟨mon (a j),(outside_mon hu.down _).mpr (ha j)⟩) ⟨b j,hb j⟩
  map_add' := by intro f t; funext j; simp
  map_smul' := by intro c f; funext j; simp

theorem socle_more (hu : Borel m l U) (g : G → Exp) (s : S → Exp)
    (ig : Function.Injective g) (isoc : Function.Injective s)
    (gen : ∀ j, g j ∉ U)
    (minimal : ∀ j a i, g j = a + e i → a ∈ U)
    (inside : ∀ b, s b ∈ U) (top : ∀ b i, s b + e i ∉ U)
    (a b : D → Exp) (ha : ∀ j, a j ∉ U) (hb : ∀ j, b j ∈ U)
    (away : ∀ j k, s k ≠ b j)
    (extra : Function.Surjective (row hu a b ha hb)) :
    Fintype.card G * Fintype.card S + Fintype.card D ≤ T (outside U) := by
  classical
  let I := outside U
  letI := hu.ideal.finite
  letI := finiteT I
  let member (j : G) : I := ⟨mon (g j),(outside_mon hu.down _).mpr (gen j)⟩
  let ev : Tangent I →ₗ[ℂ] (G × S → ℂ) := {
    toFun := fun t b => coordinates hu.down (t (member b.1)) ⟨s b.2,inside b.2⟩
    map_add' := by intro f t; funext b; simp
    map_smul' := by intro c f; funext b; simp }
  let L := row hu a b ha hb
  have hs : ∀ f, ∃ t, ev t = f ∧ L t = 0 := by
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
    refine ⟨t, ?_, ?_⟩
    · funext b
      have ht (j : G) : t (member j) = v j :=
        (tangent_mon w hu.ideal.monomial hw' (g j) (member j).property).trans (hw j)
      have hc (a b : S) : coordinates hu.down (u a) ⟨s b,inside b⟩ =
          if a = b then 1 else 0 := by
        change coeff (s b) (monomial (s a) 1) = _
        simp [coeff_monomial,isoc.eq_iff]
      change coordinates hu.down (t (member b.1)) ⟨s b.2,inside b.2⟩ = f b
      rw [ht]
      simp [v,map_sum, Finset.sum_apply,hc]
    · funext j
      change coordinates hu.down
        (t ⟨mon (a j),(outside_mon hu.down _).mpr (ha j)⟩) ⟨b j,hb j⟩ = 0
      rw [show t ⟨mon (a j),(outside_mon hu.down _).mpr (ha j)⟩ = w (a j) from
        tangent_mon w hu.ideal.monomial hw' _ _]
      by_cases hd : ∃ k, g k = a j
      · obtain ⟨k,hk⟩ := hd
        rw [← hk,hw]
        have hz (c : S) : coordinates hu.down (u c) ⟨b j,hb j⟩ = 0 := by
          change coeff (b j) (monomial (s c) 1) = 0
          simp [coeff_monomial,away j c]
        simp [v,map_sum,Finset.sum_apply,hz]
      · have h0 : w (a j) = 0 := Function.extend_apply' _ _ _ hd
        simp [h0]
  have hsur : Function.Surjective (ev.prod L) := by
    rintro ⟨f,z⟩
    obtain ⟨t,ht⟩ := extra z
    change L t = z at ht
    obtain ⟨t',he,hz⟩ := hs (f-ev t)
    exact ⟨t'+t,Prod.ext (by simp [he]) (show L (t'+t) = z by rw [map_add,hz,ht,zero_add])⟩
  have h := (ev.prod L).finrank_range_le
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,Module.finrank_prod,finrank_pi,
    finrank_pi,Fintype.card_prod] at h
  exact h
open scoped Classical in
theorem row_surj (hu : Borel m l U) (a b : D → Exp)
    (ha : ∀ j, a j ∉ U) (hb : ∀ j, b j ∈ U)
    (w : D → Exp → A (outside U))
    (hw : ∀ j u, u ∉ U → ∀ i, w j (u + e i) = q (outside U) (X i) * w j u)
    (delta : ∀ j k, coordinates hu.down (w j (a k)) ⟨b k,hb k⟩ =
      if j = k then (1 : ℂ) else 0) :
    Function.Surjective (row hu a b ha hb) := by
  classical
  let t j := toTangent (w j) hu.ideal.monomial
    (fun u h => hw j u ((outside_mon hu.down u).mp h))
  have he (j k : D) : row hu a b ha hb (t j) k = if j = k then 1 else 0 := by
    change coordinates hu.down (t j ⟨mon (a k),(outside_mon hu.down _).mpr (ha k)⟩)
      ⟨b k,hb k⟩ = _
    have h : t j ⟨mon (a k),(outside_mon hu.down _).mpr (ha k)⟩ = w j (a k) :=
      tangent_mon (w j) hu.ideal.monomial (fun u h => hw j u ((outside_mon hu.down u).mp h)) _ _
    rw [h,delta]
  intro f
  refine ⟨∑ j, f j • t j, ?_⟩
  funext k
  simp [map_sum, Finset.sum_apply,he]
end Hilbert

