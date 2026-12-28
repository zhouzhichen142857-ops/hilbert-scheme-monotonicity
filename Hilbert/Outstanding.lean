import Hilbert.Ties
namespace Hilbert
variable {l d k p m : ℕ}

def Outstanding : Prop :=
  ∀ m d k p : ℕ, 4 ≤ m → m+1 ≤ d → 4*(d-(m+1))*d < (m+1)^2 →
    k < m+1 → p+k ≤ d → ¬ TiedOrBetter m d k p →
    (∀ a, m ≤ a → sizeB (m+1) d k+p ≠ vol m a) →
    StaircaseStep m (sizeB (m+1) d k+p)

theorem final_reduction : MaximumConjecture ↔ Outstanding := by
  rw [residual_iff]
  constructor
  · intro h m d k p hm hd hq hk hp ht _
    apply h _ _ _ _ hm hd hq hk hp
    unfold TiedOrBetter at ht
    exact fun hh => ht (le_of_lt hh)
  intro h m d k p hm hd hq hk hp _
  have hc := (step_iff_rank m (sizeB (m+1) d k+p)).trans (staircase_iff _ _)
  by_cases ht : TiedOrBetter m d k p
  · exact hc.mp (tie_step (by omega) hd hk ht)
  by_cases hv : ∃ a, m ≤ a ∧ sizeB (m+1) d k+p = vol m a
  · obtain ⟨a,ha,he⟩ := hv
    have hf : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
    have h₁ := vol_mono (r := m+1) hd
    apply hc.mp
    rw [he]
    apply slab_step (by omega) ha
    unfold sizeB at he
    omega
  exact h _ _ _ _ hm hd hq hk hp ht (fun a ha he => hv ⟨a,ha,he⟩)

theorem block_four (hd : 5 ≤ d) (hhi : d ≤ 6) (hk : k < 5) (hp : p+k ≤ d)
    (hi : l = sizeB 5 d k+p) (h : ¬ TiedOrBetter 4 d k p) :
    l = 44 ∨ l = 45 ∨ l = 48 ∨ l = 49 := by
  have hv := vol_formula hd
  have hk' := sizeB_formula (show k ≤ d by omega) 5
  have h₁ := penalty_formula 4
  have h₂ := penalty_formula 5
  unfold TiedOrBetter at h
  norm_num at h
  rcases (show d = 5 ∨ d = 6 by omega) with rfl|rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> omega

theorem maximum_four (hl : 35 ≤ l) (h44 : l ≠ 44) (h45 : l ≠ 45)
    (h48 : l ≠ 48) (h49 : l ≠ 49) : M 4 l < M 5 l := by
  have h := vol_first 5
  obtain ⟨d,hd,hlo,hhi⟩ := next_block (by decide : 1 ≤ 5) (show vol 5 5 ≤ l by omega)
  by_cases hg : 7 ≤ d
  · apply maximum_slim (m := 4) (by decide) hd hlo
    have := Nat.mul_le_mul (show 8 ≤ 4*(d-(4+1)) by omega) hg
    omega
  obtain ⟨k,p,hk,hp,he⟩ := choose_layer hd hlo hhi
  have ht : TiedOrBetter 4 d k p := by
    by_contra hn
    have := block_four hd (by omega) hk hp he hn
    omega
  apply (max_iff_step (m := 4) (by decide) (by omega)).mpr
  rw [he]
  exact tie_step (m := 4) (by decide) hd hk ht

theorem first_43 (hm : 1 ≤ m) (hl : (m+1)*(m+2)*(m+3) ≤ 6*l) (hb : l ≤ 43) :
    M m l < M (m+1) l := by
  have he : m ≤ 4 := by
    by_contra hh
    have hz := Nat.mul_le_mul
      (Nat.mul_le_mul (show 6 ≤ m+1 by omega) (show 7 ≤ m+2 by omega))
      (show 8 ≤ m+3 by omega)
    omega
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl|rfl|rfl|rfl
  · exact first_maximum l (by omega)
  · exact maximum_two (by omega)
  · exact maximum_three (by omega)
  · exact maximum_four (by omega) (by omega) (by omega) (by omega) (by omega)
end Hilbert
