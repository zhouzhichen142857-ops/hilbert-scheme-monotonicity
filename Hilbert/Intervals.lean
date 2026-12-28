import Hilbert.Large

/-! The exact intervals on which the lower and upper estimates separate. -/
namespace Hilbert

set_option maxHeartbeats 1000000 in
theorem margin {m d : ℕ} (hd : m+1 ≤ d) :
    2*(widthSum (m+1) (d+1) * widthSum (m+1) d + 2*penalty m) =
    2*(2*m+1)*vol (m+1) d + (m+1)*(d-(m+1)+1)*(d+1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hw := widths_mul (show 1 ≤ m+1 by omega) (show m+1 ≤ m+1+b by omega)
  have hv := vol_formula (show m+1 ≤ m+1+b by omega)
  rw [Nat.add_sub_cancel_left] at hv ⊢
  have hv' := congrArg (fun x => x * (2*m+1)) hv
  dsimp only at hv'
  have hp := penalty_formula m
  linarith only [hw,hv',hp]

theorem step_block {m d l : ℕ} (hd : m+1 ≤ d) (hl : vol (m+1) d ≤ l)
    (h : (2*m+1)*l < widthSum (m+1) (d+1)*widthSum (m+1) d + 2*penalty m) :
    Step m l := by
  let p := l - vol (m+1) d
  have hu := filled_borel (show 1 ≤ m+1 by omega) hd p
  have he : vol (m+1) d + p = l := Nat.add_sub_of_le hl
  rw [he] at hu
  intro I hi
  refine ⟨_, hu.ideal, ?_⟩
  have h₁ := uniform_upper hi
  have h₂ := filled_lower (show 1 ≤ m+1 by omega) hd p
  omega

theorem step_interval {m d p : ℕ} (hd : m+1 ≤ d)
    (hp : 2*(2*m+1)*p < (m+1)*(d-(m+1)+1)*(d+1)) :
    Step m (vol (m+1) d+p) := by
  apply step_block hd (by omega)
  have h := margin hd
  rw [mul_add]
  rw [mul_assoc] at hp
  rw [mul_assoc 2 (2*m+1)] at h
  omega

theorem vol_first (r : ℕ) : 6*vol r r = r*(r+1)*(r+2) := by
  simpa using vol_formula (le_refl r)

theorem vol_mono {r a b : ℕ} (h : a ≤ b) : vol r a ≤ vol r b := by
  apply Finset.card_le_card
  intro t ht
  rw [mem_slab] at ht ⊢
  omega

theorem maximum_interval {m d p : ℕ} (hm : 1 ≤ m) (hd : m+1 ≤ d)
    (hp : 2*(2*m+1)*p < (m+1)*(d-(m+1)+1)*(d+1)) :
    M m (vol (m+1) d+p) < M (m+1) (vol (m+1) d+p) := by
  have hb := vol_mono (r := m+1) hd
  have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
  exact (max_iff_step hm (by omega)).mpr (step_interval hd hp)

theorem maximum_first_length {m l : ℕ} (hm : 1 ≤ m)
    (hl : 6*l = (m+1)*(m+2)*(m+3)) : M m l < M (m+1) l := by
  have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
  have eq : l = vol (m+1) (m+1) + 0 := by omega
  rw [eq]
  apply maximum_interval hm (le_refl _)
  rw [mul_zero]
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
end Hilbert
