import Hilbert.Pairs
import Hilbert.Count
noncomputable section
namespace Hilbert
open Hook MvPolynomial
variable {r d k p : ℕ}

abbrev Extras (r d k p : ℕ) := First k p ⊕ Root r d k

def src (p : ℕ) : Extras r d k p → Exp := Sum.elim (a1 d) a2
def dst (p : ℕ) : Extras r d k p → Exp := Sum.elim (b1 d) (rootB p)

theorem src_out (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : Extras r d k p) :
    src p j ∉ stairs r d k p := by
  cases j with
  | inl j => exact first_out hr hd hk j
  | inr j => exact second_out hr hk j

theorem dst_in (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : Extras r d k p) :
    dst p j ∈ stairs r d k p := by
  cases j with
  | inl j => exact first_in hr hd hk j
  | inr j => exact second_in hr hk j

theorem dst_away (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : Extras r d k p)
    (u : Border r d k) : corner p u ≠ dst p j := by
  have h := corner_spec u p
  dsimp only at h
  intro he
  rw [he] at h
  cases j with
  | inl j =>
    have h' := first_inner hr hd hk j
    simp only [dst,Sum.elim_inl] at h
    dsimp only at h'
    omega
  | inr j =>
    have h' := root_inner j p
    simp only [dst,Sum.elim_inr] at h
    dsimp only at h'
    omega

theorem first_small (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : First k p) :
    a1 d j 0 < r := by
  cases j with
  | inl j => exact hk
  | inr j =>
    have h := tip_spec (k := k) (p := p) (show 2 ≤ d by omega) j.1
    dsimp only at h
    change tip d k p j.1 0 < r
    omega

theorem full_surj (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (p : ℕ) :
    Function.Surjective (row (stairs_borel (by omega : 1 ≤ r) hd hk.le p)
      (src p) (dst p) (src_out hr hd hk) (dst_in hr hd hk)) := by
  let hu := stairs_borel (by omega : 1 ≤ r) hd hk.le p
  apply combine hu (a1 d) (b1 d) a2 (rootB p) (first_out hr hd hk)
    (first_in hr hd hk) (second_out hr hk) (second_in hr hk) (first_surj hr hd hk p)
  apply independent hu _ _ _ _ (first_out hr hd hk) (first_in hr hd hk)
    (second_out hr hk) (second_in hr hk) (fun j => xDir _ r (rootB p j))
  · exact fun j => x_rule hu r _ (root_cross hr hk j)
  · intro j i
    have he : xDir (stairs r d k p) r (rootB p j) (a2 i) =
        q (outside (stairs r d k p)) (mon (rootB p j)) := by
      simp [xDir,a2,exp_eq]
    rw [he]
    change coeff (rootB p i) (monomial (rootB p j) 1) = _
    simp [coeff_monomial,(root_inj p).eq_iff]
  · intro j i
    rw [xDir,if_neg (not_le.mpr (first_small hr hd hk i))]
    simp

set_option maxHeartbeats 450000 in
theorem comparison_lower (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (p : ℕ) :
    (2*r+1)*sizeB r d k + 3*p ≤ T (outside (stairs r d k p)) +
      2*penalty r + k*(r-k)*(r+2) := by
  have hr' : 1 ≤ r := by omega
  have hu := stairs_borel hr' hd hk.le p
  have hg (j : Option (Border r (d+1) k)) : outer p j ∉ stairs r d k p := by
    have h := outer_spec j p
    dsimp only at h
    rw [below hr' hk.le]; omega
  have hs (j : Border r d k) : corner p j ∈ stairs r d k p := by
    rw [below hr' hk.le]
    have h := corner_spec j p
    dsimp only at h
    omega
  have h := socle_more (G := Option (Border r (d+1) k)) (S := Border r d k)
    (D := Extras r d k p) hu (outer p) (corner p) (outer_inj p) (corner_inj p)
    hg (outer_min hr' hd hk.le p) hs (corner_max hr' hk.le p)
    (src p) (dst p) (src_out hr hd hk) (dst_in hr hd hk) (dst_away hr hd hk)
    (full_surj hr hd hk p)
  rw [Fintype.card_option,border_count (show r ≤ d+1 by omega) hk.le,border_count hd hk.le,
    show Fintype.card (Extras r d k p) = Fintype.card (Rim k k) + 3*p +
        Fintype.card (Root r d k) by
      simp only [Extras,First,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]] at h
  rw [← sharp_count hr' hd hk p,countB]
  omega
end Hilbert
