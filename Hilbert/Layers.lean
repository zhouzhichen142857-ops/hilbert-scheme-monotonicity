import Hilbert.Balanced

namespace Hilbert
variable {m r d k l : ℕ}

theorem sizeB_formula (h : k ≤ d) (r : ℕ) :
    2*sizeB r d k + k*k = 2*vol r d + k*(2*d+3) := by
  have he := sizeB_eq r d k
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  have h₁ := vol_formula (show k ≤ k+a by omega)
  have h₂ := vol_formula (show k ≤ k+a+1 by omega)
  rw [Nat.add_sub_cancel_left] at h₁
  rw [show k+a+1-k = a+1 by omega] at h₂
  linarith only [he,h₁,h₂]

theorem sizeB_next (h : k < d) (r : ℕ) :
    sizeB r d (k+1) + k = sizeB r d k + d + 1 := by
  linarith only [sizeB_formula h.le r, sizeB_formula (show k+1 ≤ d by omega) r]

theorem choose_layer (hd : r ≤ d) (hlo : vol r d ≤ l) (hhi : l < vol r (d+1)) :
    ∃ k p, k < r ∧ p+k ≤ d ∧ l = sizeB r d k + p := by
  have hz : sizeB r d 0 = vol r d := by
    have := sizeB_formula (Nat.zero_le d) r
    omega
  have hend : sizeB r d r = vol r (d+1) := by have := sizeB_eq r d r; omega
  have hex : ∃ j, l < sizeB r d j := ⟨r,by omega⟩
  have h := Nat.find_spec hex
  have hle := Nat.find_min' hex (m := r) (by omega)
  generalize he : Nat.find hex = n at h hle
  cases n with
  | zero => omega
  | succ k =>
    have hk := Nat.find_min hex (show k < Nat.find hex by omega)
    have heq := sizeB_next (show k < d by omega) r
    exact ⟨k,l-sizeB r d k,by omega,by omega,by omega⟩

def countB (r d k p : ℕ) :=
  (widthSum r (d+1)+k+1)*(widthSum r d+k) + 3*p

end Hilbert
