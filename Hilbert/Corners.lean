import Hilbert.Balanced

noncomputable section
namespace Hilbert
open Hook
variable {r d k p : ℕ}

def roof (d k p i j : ℕ) := level d k i + if i+j = 0 then p else 0

theorem below (hr : 1 ≤ r) (hk : k ≤ r) (a : Exp) : a ∈ stairs r d k p ↔
    a 0 < r ∧ a 0 + a 1 + a 2 < roof d k p (a 0) (a 1) := by
  rw [mem_stairs hr hk,roof]
  by_cases h : a 0 + a 1 = 0
  · rw [if_pos h,show a 0 = 0 by omega]
    omega
  · rw [if_neg h]; omega

theorem roof_le {i j i' j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    roof d k p i' j' ≤ roof d k p i j := by
  unfold roof level
  split_ifs <;> omega

def corner (p : ℕ) (u : Border r d k) :=
  exp3 u.1.val u.2.val (roof d k p u.1.val u.2.val - (u.1.val + u.2.val + 1))

theorem corner_inj (p : ℕ) : Function.Injective (corner (r := r) (d := d) (k := k) p) := by
  intro a b h
  have h0 : a.1.val = b.1.val := DFunLike.congr_fun h 0
  have h1 : a.2.val = b.2.val := DFunLike.congr_fun h 1
  exact Sigma.ext (Fin.ext h0) ((Fin.heq_ext_iff (by rw [h0])).mpr h1)

theorem corner_spec (u : Border r d k) (p : ℕ) :
    let a := corner p u
    a 0 < r ∧ a 0 + a 1 + a 2 + 1 = roof d k p (a 0) (a 1) := by
  have h := u.2.isLt
  simp only [corner,exp0,exp1,exp2,roof]
  omega

def outer (p : ℕ) : Option (Border r (d+1) k) → Exp
  | none => exp3 r 0 0
  | some u => corner p u

theorem outer_inj (p : ℕ) : Function.Injective (outer (r := r) (d := d) (k := k) p) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · rename_i u
    have h₀ : r = u.1.val := DFunLike.congr_fun h 0
    omega
  · rename_i u
    have h₀ : u.1.val = r := DFunLike.congr_fun h 0
    omega
  · exact congrArg some ((corner_inj p) h)

theorem outer_spec (j : Option (Border r (d+1) k)) (p : ℕ) :
    let a := outer p j
    (a 0 = r ∧ a 1 = 0 ∧ a 2 = 0) ∨
    (a 0 < r ∧ a 0 + a 1 + a 2 = roof d k p (a 0) (a 1)) := by
  cases j with
  | none => exact Or.inl ⟨rfl,rfl,rfl⟩
  | some u =>
    have h := corner_spec u p
    simp only [outer]
    right
    have he (i j : ℕ) : roof (d+1) k p i j = roof d k p i j + 1 := by
      unfold roof level; split_ifs <;> omega
    dsimp only at h
    rw [he] at h
    omega

theorem outer_min (hr : 1 ≤ r) (hd : r ≤ d) (hk : k ≤ r) (p : ℕ)
    (j : Option (Border r (d+1) k)) (a : Exp) (i : Fin 3) (he : outer p j = a + e i) :
    a ∈ stairs r d k p := by
  have h := outer_spec j p
  dsimp only at h
  rw [he] at h
  rw [below hr hk]
  have hm := roof_le (d := d) (k := k) (p := p)
    (show a 0 ≤ (a + e i) 0 by simp) (show a 1 ≤ (a + e i) 1 by simp)
  have hl : d ≤ roof d k p (a 0) (a 1) := by unfold roof level; split_ifs <;> omega
  fin_cases i <;> simp [e] at h hm <;> omega

theorem corner_max (hr : 1 ≤ r) (hk : k ≤ r) (p : ℕ)
    (j : Border r d k) (i : Fin 3) : corner p j + e i ∉ stairs r d k p := by
  have h := corner_spec j p
  dsimp only at h
  rw [below hr hk]
  have hm := roof_le (d := d) (k := k) (p := p)
    (show (corner p j) 0 ≤ (corner p j + e i) 0 by simp)
    (show (corner p j) 1 ≤ (corner p j + e i) 1 by simp)
  fin_cases i <;> simp [e] at hm ⊢ <;> omega
end Hilbert
