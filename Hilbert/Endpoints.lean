import Hilbert.Comparison
import Hilbert.Reduction

/-! The same balanced comparison value as in the unrestricted argument.
These predicates avoid subtraction and division on natural numbers. -/
namespace Hilbert
variable {m d k p l : ℕ}

def Beats (m d k p : ℕ) :=
  (2*m+1)*(sizeB (m+1) d k+p) + 2*penalty (m+1) + k*(m+1-k)*(m+3) <
    (2*(m+1)+1)*sizeB (m+1) d k + 3*p + 2*penalty m

theorem comparison_step (hm : 1 ≤ m) (hd : m+1 ≤ d) (hk : k < m+1)
    (h : Beats m d k p) : Step m (sizeB (m+1) d k+p) := by
  intro I hi
  have h₁ := uniform_upper hi
  have h₂ := comparison_lower (show 2 ≤ m+1 by omega) hd hk p
  refine ⟨_,(stairs_borel (by omega) hd hk.le p).ideal,?_⟩
  unfold Beats at h
  rw [show m+1+2 = m+3 by omega] at h₂
  omega

set_option maxHeartbeats 1800000 in
theorem endpoint_test (hm : 4 ≤ m) (hd : m+1 ≤ d) (hk : k < m+1) (hp : p+k ≤ d)
    (hq : (m+1)^2 ≤ 4*(d-(m+1))*d) : Beats m d k p := by
  have hc : 2 ≤ d-(m+1) := by
    by_contra h
    have hi := Nat.mul_le_mul_right d (show 4*(d-(m+1)) ≤ 4 by omega)
    have hd' : d ≤ m+2 := by omega
    have h' := Nat.mul_le_mul_left m hm
    linarith only [hq,hi,hd',h',hm]
  have h : 2*m*p + 2*m*k + 2*d ≤ 2*m*d + 2*p+2*k := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hp
    have hx := Nat.mul_le_mul_right a (show 1 ≤ m by omega)
    rw [ha]
    linarith only [hx]
  have hi := Nat.mul_le_mul_left (m+1) hq
  have hf := Nat.mul_le_mul_left k hc
  have h₁ := Nat.mul_le_mul_left (m+1+1) (cross_le (m+1) (2*k+3))
  have h₂ := congrArg (fun x => k*x*(m+3)) (Nat.sub_add_cancel hk.le)
  have hv := vol_formula hd
  have he := sizeB_formula (show k ≤ d by omega) (m+1)
  have hm' := Nat.zero_le (m^2)
  have hp₁ := penalty_formula m
  have hp₂ := penalty_formula (m+1)
  unfold Beats
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left] at hi hv hf hc
  dsimp only at h₂
  linarith only [hv,he,hp₁,hp₂,hm,hc,hi,hf,h₁,h₂,h,hm']

theorem step_slim (hm : 1 ≤ m) (hd : m+1 ≤ d) (hlo : vol (m+1) d ≤ l)
    (hhi : l < vol (m+1) (d+1)) (hq : (m+1)^2 ≤ 4*(d-(m+1))*d) : Step m l := by
  by_cases h : 4 ≤ m
  · obtain ⟨k,p,hk,hp,rfl⟩ := choose_layer hd hlo hhi
    exact comparison_step hm hd hk (endpoint_test h hd hk hp hq)
  have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
  have hl := (vol_mono (r := m+1) hd).trans hlo
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl
  · exact exponent_one l (by omega)
  · exact step_two (by omega)
  · exact step_three (by omega)

theorem maximum_slim (hm : 1 ≤ m) (hd : m+1 ≤ d) (hl : vol (m+1) d ≤ l)
    (hq : (m+1)^2 ≤ 4*(d-(m+1))*d) : M m l < M (m+1) l := by
  obtain ⟨n,hn,hlo,hhi⟩ := next_block (show 1 ≤ m+1 by omega) hl
  have hq' := hq.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right hn _)) hn)
  have h := (vol_mono (r := m+1) hd).trans hl
  have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
  exact (max_iff_step hm (by omega)).mpr (step_slim hm (hd.trans hn) hlo hhi hq')

def Residual : Prop :=
  ∀ m d k p : ℕ, 4 ≤ m → m+1 ≤ d → 4*(d-(m+1))*d < (m+1)^2 →
    k < m+1 → p+k ≤ d → ¬ Beats m d k p →
    StaircaseStep m (sizeB (m+1) d k+p)

theorem residual_iff : MaximumConjecture ↔ Residual := by
  rw [main_reduction]
  constructor
  · intro h m d k p hm hd _ _ _ _
    have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
    have hv := vol_mono (r := m+1) hd
    apply h _ _ (by omega)
    unfold sizeB
    omega
  intro h m l hm hl
  have hc := (step_iff_rank m l).trans (staircase_iff m l)
  by_cases hm4 : 4 ≤ m
  · have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
    obtain ⟨d,hd,hlo,hhi⟩ := next_block (show 1 ≤ m+1 by omega)
      (show vol (m+1) (m+1) ≤ l by omega)
    by_cases hq : (m+1)^2 ≤ 4*(d-(m+1))*d
    · exact hc.mp (step_slim (by omega) hd hlo hhi hq)
    obtain ⟨k,p,hk,hp,rfl⟩ := choose_layer hd hlo hhi
    by_cases hw : Beats m d k p
    · exact hc.mp (comparison_step (by omega) hd hk hw)
    exact h _ _ _ _ hm4 hd (by omega) hk hp hw
  apply hc.mp
  rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl
  · exact step_two (by omega)
  · exact step_three (by omega)
end Hilbert
