import Hilbert.Root
import Hilbert.Layers
namespace Hilbert
variable {r d k p : ℕ}
theorem root_count (hr : 1 ≤ r) (hd : r ≤ d) (hk : k < r) :
    2*Fintype.card (Root r d k) = (d-r)*(r*d+2*k) := by
  unfold Root
  rw [Fintype.card_sigma,Finset.mul_sum]
  have hh (j : Fin (d-r)) :
      2 * Fintype.card (Border r (r+j.val) k) = r*r+r+2*k + 2*r*j.val := by
    rw [border_count (by omega) hk.le]
    have hw := width_formula hr (show r ≤ r+j.val by omega)
    linarith
  simp_rw [hh]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => i)]
  have hs := Finset.sum_range_id_mul_two (d-r)
  have h : (d-r)*(d-r-1) + (d-r) = (d-r)*(d-r) := by
    by_cases he : d-r = 0
    · simp [he]
    · rw [← Nat.mul_succ,show (d-r-1).succ = d-r by omega]
  have ha := congrArg (fun x => r*x) hs
  have hb := congrArg (fun x => r*x) h
  have hc := congrArg (fun x => (d-r)*r*x) (Nat.sub_add_cancel hd)
  dsimp only at ha hb hc
  linarith only [ha,hb,hc]

theorem rim_square (k : ℕ) : 2*Fintype.card (Rim k k) = k*(k+1) := by
  by_cases h : k = 0
  · subst k
    simp [Rim]
  change 2 * widthSum k k = _
  linarith only [width_formula (by omega : 1 ≤ k) (le_refl k)]

set_option maxHeartbeats 1600000 in
theorem sharp_count (hr : 1 ≤ r) (hd : r ≤ d) (hk : k < r) (p : ℕ) :
    countB r d k p + Fintype.card (Rim k k) + Fintype.card (Root r d k) +
      2*penalty r + k*(r-k)*(r+2) = (2*r+1)*sizeB r d k + 3*p := by
  have hw := widths_mul hr hd
  have h₁ := width_formula hr hd
  have h₂ := width_formula hr (show r ≤ d+1 by omega)
  have h₃ := sizeB_formula (show k ≤ d by omega) r
  have h₄ := vol_formula hd
  have a := congrArg (fun x => x*(k+1)) h₁
  have b := congrArg (fun x => x*k) h₂
  have e := congrArg (fun x => x*(2*r+1)) h₃
  have f := congrArg (fun x => x*(2*r+1)) h₄
  have g := congrArg (fun x => k*x*(r+2)) (Nat.sub_add_cancel hk.le)
  have h := root_count hr hd hk
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hd
  dsimp only [countB] at a b e f g ⊢
  rw [Nat.add_sub_cancel_left] at f
  conv_rhs at h => rw [Nat.add_sub_cancel_left]
  linarith only [a,b,e,f,g,h,hw,rim_square k,penalty_formula r]
end Hilbert
