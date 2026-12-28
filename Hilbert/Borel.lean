import Hilbert.Feasible
/-! The finite staircase presentation, in both directions. -/
noncomputable section
namespace Hilbert
open MvPolynomial
structure Borel (m l : ℕ) (U : Finset Exp) : Prop where
  down : Down U
  move : ∀ (a : Exp) (i j : Fin 3), i < j → a + e i ∈ U → a + e j ∈ U
  stop : Finsupp.single 0 m ∉ U
  earlier : ∀ k < m, Finsupp.single 0 k ∈ U
  size : U.card = l

variable {I : Ideal R} {U : Finset Exp} {m l : ℕ}

theorem Borel.ideal (h : Borel m l U) : InClass m l (outside U) where
  monomial f hf a ha := (outside_mon h.down _).mpr ((outside_mem h.down f).mp hf _ ha)
  stable a i j hij ha := (outside_mon h.down _).mpr
    (fun hb => (outside_mon h.down _).mp ha (h.move a i j hij hb))
  power := by
    rw [X_pow_eq_monomial]
    exact (outside_mon h.down _).mpr h.stop
  least k hk := by
    rw [X_pow_eq_monomial]
    exact fun he => (outside_mon h.down _).mp he (h.earlier k hk)
  finite := Module.Finite.of_injective _ (coord_bij h.down).1
  length := (colength h.down).trans h.size

theorem standard_down (a b : Exp) (hab : a ≤ b) (hb : mon b ∉ I) : mon a ∉ I := by
  intro ha
  obtain ⟨c,rfl⟩ := le_iff_exists_add.mp hab
  apply hb
  have h := I.mul_mem_right (mon c) ha
  simpa only [mon,monomial_mul,one_mul] using h

theorem extract (hi : InClass m l I) : ∃ U : Finset Exp, Borel m l U ∧ outside U = I := by
  classical
  let S := {a : Exp | mon a ∉ I}
  have hf : S.Finite := by
    by_contra h
    obtain ⟨V,hv,he⟩ := Set.Infinite.exists_subset_card_eq h (l+1)
    have hu := standard_bound (U := V) hi (fun a ha => hv ha)
    omega
  let U := hf.toFinset
  have hu (a : Exp) : a ∈ U ↔ mon a ∉ I := hf.mem_toFinset
  have hd : Down U :=
    fun a b hab hb => (hu a).mpr (standard_down a b hab ((hu b).mp hb))
  have he : outside U = I := by
    ext p
    rw [outside_mem hd]
    constructor
    · intro h
      rw [as_sum p]
      apply I.sum_mem
      intro a ha
      have hm : mon a ∈ I := by
        by_contra hc
        exact h a ha ((hu _).mpr hc)
      have hg := I.mul_mem_left (C (coeff a p)) hm
      rw [C_mul', mon, ← (monomial a).map_smul, smul_eq_mul, mul_one] at hg
      exact hg
    · exact fun hp a ha hs => (hu a).mp hs (hi.monomial p hp a ha)
  refine ⟨U, ⟨hd,?_,?_,?_,?_⟩, he⟩
  · intro a i j hij ha
    exact (hu _).mpr (fun h => (hu _).mp ha (hi.stable a i j hij h))
  · intro ha
    apply (hu _).mp ha
    simpa only [X_pow_eq_monomial,mon] using hi.power
  · intro k hk
    apply (hu _).mpr
    simpa only [X_pow_eq_monomial,mon] using hi.least k hk
  · rw [← colength hd, he, hi.length]
end Hilbert
