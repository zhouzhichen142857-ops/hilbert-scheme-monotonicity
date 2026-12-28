import Hilbert
import Mathlib.Data.Nat.Choose.Basic

/-!
Independent statement review. Read through "End of the specification" first.
This section deliberately uses no project definitions. The proof below
checks equivalence of propositions. It does not prove either proposition.
-/
noncomputable section
namespace HumanReview
open MvPolynomial Module

abbrev S := MvPolynomial (Fin 3) ℂ
abbrev Power := Fin 3 →₀ ℕ

/-- Index 0 is x, index 1 is y, index 2 is z. -/
def admissible (m l : ℕ) (I : Ideal S) : Prop :=
  (FiniteDimensional ℂ (S ⧸ I) ∧ finrank ℂ (S ⧸ I) = l) ∧
  (∀ n : ℕ, (X (0 : Fin 3) : S)^n ∈ I ↔ m ≤ n) ∧
  (∀ f ∈ I, ∀ a : Power, coeff a f ≠ 0 → monomial a 1 ∈ I) ∧
  (∀ a : Power, ∀ i j : Fin 3, i < j →
    monomial a 1 * X j ∈ I → monomial a 1 * X i ∈ I)

/-- Scalars for linearity are S, whereas dimension is over ℂ. -/
def dimensionAt (I : Ideal S) := finrank ℂ (I →ₗ[S] (S ⧸ I))

/-- At the same length, each exponent-m ideal can be strictly beaten. -/
def claim : Prop :=
  ∀ m l : ℕ, 1 ≤ m → Nat.choose (m+3) 3 ≤ l →
    ∀ I : Ideal S, admissible m l I →
      ∃ J : Ideal S, admissible (m+1) l J ∧ dimensionAt I < dimensionAt J

/- End of the specification. -/

theorem mono_mul_var (a : Power) (i : Fin 3) :
    monomial a (1 : ℂ) * X i = Hilbert.mon (a + Hilbert.e i) := by
  rw [Hilbert.mon, Hilbert.e, monomial_add_single, pow_one]

theorem same_class (m l : ℕ) (I : Ideal S) :
    admissible m l I ↔ Hilbert.InClass m l I := by
  constructor
  · rintro ⟨⟨hf,hl⟩,hx,hm,hs⟩
    refine ⟨?_,?_,(hx m).mpr le_rfl,?_,hf,hl⟩
    · intro f h a ha
      exact hm f h a (mem_support_iff.mp ha)
    · intro a i j hij h
      rw [← mono_mul_var] at h ⊢
      exact hs a i j hij h
    · exact fun n hn h => (not_le_of_gt hn) ((hx n).mp h)
  · intro h
    refine ⟨⟨h.finite,h.length⟩,?_,?_,?_⟩
    · intro n
      constructor
      · exact fun hn => le_of_not_gt (fun hlt => h.least _ hlt hn)
      · intro hn
        obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_add]
        exact I.mul_mem_right _ h.power
    · exact fun f hf a ha => h.monomial f hf a (mem_support_iff.mpr ha)
    · intro a i j hij ha
      rw [mono_mul_var] at ha ⊢
      exact h.stable a i j hij ha

theorem same_length_test (m l : ℕ) :
    Nat.choose (m+3) 3 ≤ l ↔ (m+1)*(m+2)*(m+3) ≤ 6*l := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m+3) 3
  have h' : (m+1)*(m+2)*(m+3) = 6*Nat.choose (m+3) 3 := by
    norm_num [Nat.descFactorial,Nat.factorial] at h
    rw [show m+3-2 = m+1 by omega] at h
    linarith
  omega

theorem same_statement : claim ↔ Hilbert.MaximumConjecture := by
  unfold claim Hilbert.MaximumConjecture
  simp only [same_length_test, same_class]
  refine forall_congr' fun m => forall_congr' fun l => ?_
  constructor
  · exact fun h hm hl => (Hilbert.max_iff_step hm hl).mpr (h hm hl)
  · exact fun h hm hl => (Hilbert.max_iff_step hm hl).mp (h hm hl)

#check HumanReview.same_statement
#print axioms same_statement
#check Hilbert.feasible
#check Hilbert.attained
#check Hilbert.finiteT
#check Hilbert.final_reduction
#check Hilbert.sufficient
#print axioms Hilbert.sufficient
end HumanReview
