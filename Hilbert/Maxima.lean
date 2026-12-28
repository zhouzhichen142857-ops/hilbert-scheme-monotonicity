import Hilbert.Formula
import Hilbert.Witness
import Mathlib.Data.Nat.Lattice

/-! Maxima, their attainment on nonempty classes, and the exact remaining problem. -/
noncomputable section
namespace Hilbert
open Module
def values (m l : ℕ) : Set ℕ := {d | ∃ I : Ideal R, InClass m l I ∧ T I = d}
def M (m l : ℕ) := sSup (values m l)
def MaximumConjecture : Prop :=
  ∀ m l : ℕ, 1 ≤ m → (m+1)*(m+2)*(m+3) ≤ 6*l → M m l < M (m+1) l

theorem bounded (m l : ℕ) : BddAbove (values m l) := by
  refine ⟨l + 3*(l*l), ?_⟩
  rintro _ ⟨I,hI,rfl⟩
  letI := hI.finite
  have h := tangent_formula I
  have b : finrank ℂ (Solutions I) ≤ finrank ℂ (Triple I) := Submodule.finrank_le _
  have c : finrank ℂ (Triple I) = 3*(l*l) := by
    unfold Triple E Module.End
    rw [finrank_pi_fintype]
    simp [finrank_linearMap ℂ ℂ (A I) (A I), hI.length]
  rw [hI.length] at h
  change T I ≤ _
  omega

theorem le_maximum {m l : ℕ} {I : Ideal R} (hi : InClass m l I) : T I ≤ M m l :=
  le_csSup (bounded m l) (show T I ∈ values m l from ⟨I,hi,rfl⟩)

theorem attained {m l : ℕ} (h : ∃ I, InClass m l I) :
    ∃ I : Ideal R, InClass m l I ∧ T I = M m l := by
  obtain ⟨I,hi⟩ := h
  exact Nat.sSup_mem (s := values m l) ⟨T I,I,hi,rfl⟩ (bounded m l)

theorem step_max {m l : ℕ} (h : ∃ I, InClass m l I) :
    Step m l ↔ M m l < M (m+1) l := by
  constructor
  · intro s
    obtain ⟨I,hi,he⟩ := attained h
    obtain ⟨J,hj,lt⟩ := s I hi
    exact he ▸ lt_of_lt_of_le lt (le_maximum hj)
  · intro hlt I hi
    have hne : (values (m+1) l).Nonempty := by
      by_contra hempty
      have hz : M (m+1) l = 0 := by
        rw [M, Set.not_nonempty_iff_eq_empty.mp hempty, csSup_empty]
        rfl
      omega
    obtain ⟨J,hj,he⟩ := (show M (m+1) l ∈ values (m+1) l from Nat.sSup_mem hne (bounded _ _))
    exact ⟨J,hj,he.symm ▸ lt_of_le_of_lt (le_maximum hi) hlt⟩

theorem first_gap (l : ℕ) (hl : 4 ≤ l) : M 1 l + 3 ≤ M 2 l := by
  have upper : M 1 l ≤ 3*l := by
    apply csSup_le'
    rintro _ ⟨I,hI,rfl⟩
    letI := hI.finite
    have h := plane_bound I (by simpa using hI.power)
    rwa [hI.length] at h
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, 2 ≤ n ∧ l = n+2 := ⟨l-2,by omega,by omega⟩
  exact le_trans (Nat.add_le_add_right upper 3)
    ((Hook.lower hn).trans (le_maximum (Hook.inClass hn)))

theorem first_maximum (l : ℕ) (hl : 4 ≤ l) : M 1 l < M 2 l := by
  have := first_gap l hl
  omega

theorem remaining_iff : StrictMonotonicity ↔
    ∀ m l : ℕ, 2 ≤ m → (m+1)*(m+2)*(m+3) ≤ 6*l → RankStep m l := by
  constructor
  · exact fun h m l hm hl => (step_iff_rank m l).mp (h m l (by omega) hl)
  · intro h m l hm hl
    by_cases he : m = 1
    · subst m
      exact exponent_one l (by omega)
    exact (step_iff_rank m l).mpr (h m l (by omega) hl)
end Hilbert
