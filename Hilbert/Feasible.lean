import Hilbert.Staircase
import Hilbert.Simplex
import Hilbert.Maxima

/-! Exact feasibility threshold and the relation between the maximum and
pointwise formulations of the problem. -/
noncomputable section
namespace Hilbert
open MvPolynomial Hook
variable {m p l : ℕ} {I : Ideal R}

theorem padded_down (m p : ℕ) : Down (padded m p) := by
  intro a b h hb
  rw [mem_padded] at hb ⊢
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  omega

theorem padded_class (hm : 1 ≤ m) (p : ℕ) :
    InClass m ((simplex m).card + p) (outside (padded m p)) where
  monomial f h a ha := (outside_mon (padded_down m p) a).mpr
    ((outside_mem (padded_down m p) f).mp h a ha)
  stable := by
    intro a i j hij h
    rw [outside_mon (padded_down m p), mem_padded] at h ⊢
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals simp [e] at h ⊢; omega
  power := by
    rw [X_pow_eq_monomial]
    apply (outside_mon (padded_down m p) _).mpr
    rw [mem_padded]
    simp
    omega
  least k hk := by
    rw [X_pow_eq_monomial]
    intro h
    apply (outside_mon (padded_down m p) _).mp h
    rw [mem_padded]
    simp [hk]
  finite := Module.Finite.of_injective _ (coord_bij (padded_down m p)).1
  length := by rw [colength (padded_down m p),count_padded]

theorem exp_add_x (x y z : ℕ) : exp3 x y z + e 0 = exp3 (x+1) y z := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [e]
theorem exp_add_y (x y z : ℕ) : exp3 x y z + e 1 = exp3 x (y+1) z := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [e]
theorem exp_add_z (x y z : ℕ) : exp3 x y z + e 2 = exp3 x y (z+1) := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [e]

theorem pure_of_mem (hi : InClass m l I) (x y z : ℕ) (h : mon (exp3 x y z) ∈ I) :
    X (0 : Fin 3) ^ (x+y+z) ∈ I := by
  induction z generalizing x with
  | succ z ih =>
    rw [← exp_add_z] at h
    have h' := hi.stable _ 0 2 (by decide) h
    rw [exp_add_x] at h'
    rw [show x+y+(z+1) = x+1+y+z by omega]
    exact ih _ h'
  | zero =>
    induction y generalizing x with
    | succ y ih =>
      rw [← exp_add_y] at h
      have h' := hi.stable _ 0 1 (by decide) h
      rw [exp_add_x] at h'
      rw [show x+(y+1)+0 = x+1+y+0 by omega]
      exact ih _ h'
    | zero =>
      have he : exp3 x 0 0 = Finsupp.single 0 x := by
        apply Finsupp.ext
        intro i
        fin_cases i <;> simp
      rw [he] at h
      rw [Nat.add_zero, X_pow_eq_monomial]
      exact h

theorem feasible (hm : 1 ≤ m) :
    (∃ I : Ideal R, InClass m l I) ↔ m*(m+1)*(m+2) ≤ 6*l := by
  have hc := count_simplex m
  constructor
  · rintro ⟨I,hi⟩
    have hs : ∀ a ∈ simplex m, mon a ∉ I := by
      intro a ha h
      rw [mem_simplex] at ha
      exact hi.least _ ha (pure_of_mem hi _ _ _ (by rw [exp_eq]; exact h))
    have hb := standard_bound hi hs
    omega
  · intro h
    refine ⟨outside (padded m (l-(simplex m).card)), ?_⟩
    have t := padded_class hm (l-(simplex m).card)
    rwa [Nat.add_sub_of_le (by omega : (simplex m).card ≤ l)] at t

theorem max_iff_step (hm : 1 ≤ m) (hl : (m+1)*(m+2)*(m+3) ≤ 6*l) :
    M m l < M (m+1) l ↔ Step m l := by
  apply (step_max ((feasible hm).mpr ?_)).symm
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ (m+1)))
    (Nat.le_succ (m+2))) hl

theorem exact_reduction : MaximumConjecture ↔
    ∀ m l : ℕ, 2 ≤ m → (m+1)*(m+2)*(m+3) ≤ 6*l → RankStep m l := by
  rw [← remaining_iff]
  constructor
  · exact fun h m l hm hl => (max_iff_step hm hl).mp (h m l hm hl)
  · exact fun h m l hm hl => (max_iff_step hm hl).mpr (h m l hm hl)
end Hilbert
