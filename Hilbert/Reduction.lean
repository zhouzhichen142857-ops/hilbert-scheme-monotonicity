import Hilbert.Quadratic
import Hilbert.Classification
import Hilbert.Shifts

namespace Hilbert
variable {l d k p m : ℕ}

theorem block_three (hd : 4 ≤ d) (hhi : d ≤ 5) (hk : k < 4) (hp : p+k ≤ d)
    (hi : l = sizeB 4 d k+p) :
    7*l < countB 4 d k p + 2*penalty 3 ∨ (l = 28 ∧ 184 < countB 4 d k p) := by
  have hv := vol_formula hd
  have hk' := sizeB_formula (show k ≤ d by omega) 4
  have h₁ := width_formula (by decide : 1 ≤ 4) hd
  have h₂ := width_formula (by decide : 1 ≤ 4) (show 4 ≤ d+1 by omega)
  have h₃ := penalty_formula 3
  unfold countB
  rcases (show d = 4 ∨ d = 5 by omega) with rfl|rfl
  · have a : widthSum 4 5 = 14 := by rw [show 4+1=5 from rfl] at h₂; omega
    have b : widthSum 4 4 = 10 := by omega
    rw [a,b]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl <;> omega
  · have a : widthSum 4 6 = 18 := by rw [show 5+1=6 from rfl] at h₂; omega
    have b : widthSum 4 5 = 14 := by omega
    rw [a,b]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl <;> omega

theorem step_three (hl : 20 ≤ l) : Step 3 l := by
  have h := vol_first 4
  obtain ⟨d,hd,hlo,hhi⟩ := next_block (by decide : 1 ≤ 4) (show vol 4 4 ≤ l by omega)
  by_cases hg : 6 ≤ d
  · apply step_quadratic (m := 3) (by decide) hd hlo hhi
    have := Nat.mul_le_mul (show 4 ≤ 2*(d-(3+1)) by omega) hg
    omega
  obtain ⟨k,p,hk,hp,he⟩ := choose_layer hd hlo hhi
  rcases block_three hd (by omega) hk hp he with hwin|⟨he',hc⟩
  · subst l
    exact balanced_step (m := 3) (by decide) hd hk.le hwin
  intro I hI
  have hu := (stairs_borel (by decide : 1 ≤ 4) hd hk.le p).ideal
  rw [← he] at hu
  have hlow : countB 4 d k p ≤ T (outside (stairs 4 d k p)) :=
    balanced_lower (by decide) hd hk.le p
  rw [he'] at hI
  exact ⟨_,hu,lt_of_le_of_lt (upper28 hI) (lt_of_lt_of_le hc hlow)⟩

theorem maximum_three (hl : 20 ≤ l) : M 3 l < M 4 l :=
  (max_iff_step (m := 3) (by decide) (by omega)).mpr (step_three hl)

def SmallRange : Prop :=
  ∀ m d k p : ℕ, 4 ≤ m → m+1 ≤ d → 2*(d-(m+1))*d < (m+1)^2 →
    k < m+1 → p+k ≤ d →
    countB (m+1) d k p + 2*penalty m ≤ (2*m+1)*(sizeB (m+1) d k+p) →
    StaircaseStep m (sizeB (m+1) d k+p)

theorem sharper_reduction : MaximumConjecture ↔ SmallRange := by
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
    by_cases hq : (m+1)^2 ≤ 2*(d-(m+1))*d
    · exact hc.mp (step_quadratic (by omega) hd hlo hhi hq)
    obtain ⟨k,p,hk,hp,rfl⟩ := choose_layer hd hlo hhi
    by_cases hw : (2*m+1)*(sizeB (m+1) d k+p) < countB (m+1) d k p + 2*penalty m
    · exact hc.mp (balanced_step (by omega) hd hk.le hw)
    exact h _ _ _ _ hm4 hd (by omega) hk hp (le_of_not_gt hw)
  apply hc.mp
  rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl
  · exact step_two (by omega)
  · exact step_three (by omega)
end Hilbert
