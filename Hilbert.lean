import Hilbert.Gap
import Hilbert.Outstanding
import Hilbert.Endpoints
import Hilbert.Shifts
import Hilbert.Sharp
import Hilbert.Boxes

/-! A precise description of the remaining cases. -/
namespace Hilbert

def Remaining : Prop :=
  ∀ m d p : ℕ, 2 ≤ m → m+1 ≤ d → d < 5*(m+1) →
    vol (m+1) d + p < vol (m+1) (d+1) →
    (m+1)*(d-(m+1)+1)*(d+1) + 2*widthSum (m+1) d ≤ 2*(2*m+1)*p →
    StaircaseStep m (vol (m+1) d + p)

theorem reduction : MaximumConjecture ↔ Remaining := by
  rw [main_reduction]
  constructor
  · intro h m d p hm hd _ _ _
    have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
    have hv := vol_mono (r := m+1) hd
    exact h m _ hm (by omega)
  · intro h m l hm hl
    have he : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
    obtain ⟨d,hd,hlo,hhi⟩ := next_block (show 1 ≤ m+1 by omega)
      (show vol (m+1) (m+1) ≤ l by omega)
    by_cases hg : 5*(m+1) ≤ d
    · have h₁ := dominates (by omega : 1 ≤ m) hg
      have h₂ := Nat.mul_le_mul_left (2*m+1) (Nat.le_of_lt hhi)
      exact (staircase_iff _ _).mp ((step_iff_rank _ _).mp (step_block hd hlo (by omega)))
    let p := l - vol (m+1) d
    have hp : l = vol (m+1) d + p := (Nat.add_sub_of_le hlo).symm
    rw [hp]
    by_cases hk : 2*(2*m+1)*p < (m+1)*(d-(m+1)+1)*(d+1) + 2*widthSum (m+1) d
    · exact (staircase_iff _ _).mp ((step_iff_rank _ _).mp (sharp_step hd hk))
    · exact h m d p hm hd (by omega) (by omega) (le_of_not_gt hk)

end Hilbert
