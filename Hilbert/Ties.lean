import Hilbert.Endpoints

namespace Hilbert
variable {m d k p l a : ℕ}

set_option maxHeartbeats 1600000 in
theorem slab_matching (u k : ℕ) (hm : m = u+k+1) :
    vol m (m+u+2) = sizeB (m+1) (m+u+1) k + (u+2)*(u+1) ∧
      Beats m (m+u+1) k ((u+2)*(u+1)) := by
  subst m
  let m := u+k+1
  have h := vol_formula (show m ≤ m+u+2 by omega)
  have h' := vol_formula (show m+1 ≤ m+u+1 by omega)
  have he := sizeB_formula (show k ≤ m+u+1 by omega) (m+1)
  rw [show m+u+2-m = u+2 by omega] at h
  rw [show m+u+1-(m+1) = u by omega] at h'
  have f := penalty_formula m
  have f' := penalty_formula (m+1)
  change vol m (m+u+2) = sizeB (m+1) (m+u+1) k + (u+2)*(u+1) ∧
      Beats m (m+u+1) k ((u+2)*(u+1))
  unfold Beats
  rw [show m+1-k = u+2 by unfold m; omega]
  dsimp only [m] at h h' he f f' ⊢
  constructor
  · linarith only [h,h',he]
  · linarith only [h',he,f,f',Nat.zero_le (u^2),Nat.zero_le u]

theorem slab_step (hm : 1 ≤ m) (ha : m ≤ a)
    (hl : (m+1)*(m+2)*(m+3) ≤ 6*vol m a) : Step m (vol m a) := by
  have hmin : m+2 ≤ a := by
    by_contra h
    have hi := vol_mono (r := m) (show a ≤ m+1 by omega)
    have hv := vol_formula (show m ≤ m+1 by omega)
    rw [show m+1-m = 1 by omega] at hv
    linarith only [hv,hi,hl]
  by_cases ht : a ≤ 2*m+1
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hmin
    let k := m-1-u
    have hh : m = u+k+1 := by unfold k; omega
    obtain ⟨he,hb⟩ := slab_matching u k hh
    rw [show a = m+u+2 by omega, he]
    exact comparison_step hm (by omega) (by omega) hb
  have hv := vol_formula (show m+1 ≤ 2*m+1 by omega)
  have hv' := vol_formula (show m ≤ 2*m+2 by omega)
  rw [show 2*m+1-(m+1) = m by omega] at hv
  rw [show 2*m+2-m = m+2 by omega] at hv'
  have h₁ : vol (m+1) (2*m+1) ≤ vol m (2*m+2) := by
    linarith only [hv,hv',Nat.mul_le_mul_left m hm,hm]
  have hq : (m+1)^2 ≤ 4*(2*m+1-(m+1))*(2*m+1) := by
    rw [show 2*m+1-(m+1) = m by omega]
    linarith only [hm,Nat.zero_le (m^2)]
  apply (max_iff_step hm hl).mp
  exact maximum_slim hm (by omega) (h₁.trans (vol_mono (by omega))) hq

def TiedOrBetter (m d k p : ℕ) :=
  (2*m+1)*(sizeB (m+1) d k+p) + 2*penalty (m+1) + k*(m+1-k)*(m+3) ≤
    (2*(m+1)+1)*sizeB (m+1) d k + 3*p + 2*penalty m

theorem tie_step (hm : 2 ≤ m) (hd : m+1 ≤ d) (hk : k < m+1)
    (h : TiedOrBetter m d k p) : Step m (sizeB (m+1) d k+p) := by
  intro I hi
  by_cases he : (2*m+1)*(sizeB (m+1) d k+p) < T I + 2*penalty m + 2
  · obtain ⟨a,ha,hv,_⟩ := near_equality hi hm he
    have hl : (m+1)*(m+2)*(m+3) ≤ 6*vol m a := by
      have hf : 6*vol (m+1) (m+1) = (m+1)*(m+2)*(m+3) := vol_first (m+1)
      have h₁ := vol_mono (r := m+1) hd
      unfold sizeB at hv
      omega
    rw [hv] at hi ⊢
    exact slab_step (by omega) ha hl I hi
  have h₂ := comparison_lower (show 2 ≤ m+1 by omega) hd hk p
  refine ⟨_,(stairs_borel (by omega) hd hk.le p).ideal,?_⟩
  unfold TiedOrBetter at h
  rw [show m+1+2 = m+3 by omega] at h₂
  omega
end Hilbert
