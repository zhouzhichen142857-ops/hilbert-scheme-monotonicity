import Hilbert.Columns
noncomputable section
namespace Hilbert
open Hook MvPolynomial
variable {r d k p : ℕ}

set_option maxHeartbeats  1000000 in
theorem balanced_lower (hr : 2 ≤ r) (hd : r ≤ d) (hk : k ≤ r) (p : ℕ) :
    (widthSum r (d+1)+k+1)*(widthSum r d+k) + 3*p ≤ T (outside (stairs r d k p)) := by
  have hr' : 1 ≤ r := by omega
  have hu := stairs_borel hr' hd hk p
  have ha (j : Fin 3 × Fin p) : tip d k p j.1 ∉ stairs r d k p := by
    rw [below hr' hk]
    have h := tip_spec (k := k) (p := p) (show 2 ≤ d by omega) j.1
    dsimp only at h
    omega
  have h0 : 1 ≤ level d k 0 := by unfold level; split <;> omega
  have hb (j : Fin 3 × Fin p) : exp3 0 0 (indexZ d k j.2) ∈ stairs r d k p := by
    rw [below hr' hk]
    simp [roof,indexZ]
    omega
  have hg (j : Option (Border r (d+1) k)) : outer p j ∉ stairs r d k p := by
    have h := outer_spec j p
    dsimp only at h
    rw [below hr' hk]; omega
  have hs (j : Border r d k) : corner p j ∈ stairs r d k p := by
    rw [below hr' hk]
    have h := corner_spec j p
    dsimp only at h
    omega
  have he (j : Fin 3 × Fin p) (u : Border r d k) :
      corner p u ≠ exp3 0 0 (indexZ d k j.2) := by
    intro hh
    have h := corner_spec u p
    dsimp only at h
    rw [hh] at h
    simp [roof,indexZ] at h
    omega
  have h := socle_more (G := Option (Border r (d+1) k)) (S := Border r d k) (D := Fin 3 × Fin p) hu (outer p) (corner p) (outer_inj p) (corner_inj p)
    hg (outer_min hr' hd hk p) hs (corner_max hr' hk p)
    (fun j => tip d k p j.1) (fun j => exp3 0 0 (indexZ d k j.2)) ha hb he
    (tail_surj hr hd hk ha hb)
  rw [Fintype.card_option,border_count (show r ≤ d+1 by omega) hk,border_count hd hk,
    show Fintype.card (Fin 3 × Fin p) = 3*p by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]] at h
  exact h
end Hilbert
