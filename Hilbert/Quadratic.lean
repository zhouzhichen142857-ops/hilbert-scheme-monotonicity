import Hilbert.Slack
import Hilbert.BalLower

namespace Hilbert
variable {m d k p l : ℕ}

theorem balanced_step (hm : 1 ≤ m) (hd : m+1 ≤ d) (hk : k ≤ m+1)
    (h : (2*m+1)*(sizeB (m+1) d k+p) < countB (m+1) d k p + 2*penalty m) :
    Step m (sizeB (m+1) d k+p) := by
  intro I hi
  have hl : countB (m+1) d k p ≤ T (outside (stairs (m+1) d k p)) :=
    balanced_lower (by omega) hd hk p
  have hu := uniform_upper hi
  exact ⟨_, (stairs_borel (by omega) hd hk p).ideal,by omega⟩

theorem step_quadratic (hm : 1 ≤ m) (hd : m+1 ≤ d)
    (hl : vol (m+1) d ≤ l) (hhi : l < vol (m+1) (d+1))
    (hq : (m+1)^2 ≤ 2*(d-(m+1))*d) : Step m l := by
  obtain ⟨k,p,hk,hp,rfl⟩ := choose_layer hd hl hhi
  exact balanced_step hm hd hk.le (quadratic_wins hm hd hk.le hp hq)

theorem maximum_quadratic (hm : 1 ≤ m) (hd : m+1 ≤ d) (hl : vol (m+1) d ≤ l)
    (hq : (m+1)^2 ≤ 2*(d-(m+1))*d) : M m l < M (m+1) l := by
  obtain ⟨n,hn,hlo,hhi⟩ := next_block (show 1 ≤ m+1 by omega) hl
  have hq' := hq.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hn _)) hn)
  have h := (vol_mono (r := m+1) hd).trans hl
  have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
  exact (max_iff_step hm (by omega)).mpr (step_quadratic hm (hd.trans hn) hlo hhi hq')

theorem step_two (hl : 10 ≤ l) : Step 2 l := by
  have h := vol_first 3
  obtain ⟨d,hd,hlo,hhi⟩ := next_block (by decide : 1 ≤ 3) (show vol 3 3 ≤ l by omega)
  obtain ⟨k,p,hk,hp,rfl⟩ := choose_layer hd hlo hhi
  exact balanced_step (m := 2) (by decide) hd hk.le (two_wins hd hk hp)

theorem maximum_two (hl : 10 ≤ l) : M 2 l < M 3 l :=
  (max_iff_step (m := 2) (by decide) (by omega)).mpr (step_two hl)
end Hilbert
