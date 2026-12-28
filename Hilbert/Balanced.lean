import Hilbert.Sharp
/-! Intermediate balanced staircases, with one adjustable column. -/
noncomputable section
namespace Hilbert
open Finset Hook

def level (d k i : ℕ) := if i < k then d + 1 else d

def layer (k d : ℕ) := slab k (d+1) \ slab k d
def sizeB (r d k : ℕ) := vol r d + (layer k d).card
def stairs (r d k p : ℕ) :=
  (slab r d ∪ layer k d) ∪ tailZ (level d k 0) p

variable {r d k p : ℕ}

theorem layer_mem (a : Exp) : a ∈ layer k d ↔
    a 0 < k ∧ a 0 + a 1 + a 2 = d := by
  rw [layer,mem_sdiff,mem_slab,mem_slab]
  omega

theorem sizeB_eq (r d k : ℕ) :
    sizeB r d k + vol k d = vol r d + vol k (d+1) := by
  have h := vol_mono (r := k) (show d ≤ d+1 by omega)
  unfold sizeB layer
  rw [card_sdiff_of_subset (show slab k d ⊆ slab k (d+1) from by
    intro a ha; rw [mem_slab] at *; omega)]
  unfold vol at *
  omega

theorem mem_stairs (hr : 1 ≤ r) (hk : k ≤ r) (a : Exp) : a ∈ stairs r d k p ↔
    (a 0 < r ∧ a 0 + a 1 + a 2 < level d k (a 0)) ∨
    (a 0 = 0 ∧ a 1 = 0 ∧ a 2 < level d k 0 + p ∧ 0 < r) := by
  rw [stairs,mem_union,mem_union,mem_slab,layer_mem,mem_tailZ]
  unfold level
  split_ifs <;> omega

theorem stairs_borel (hr : 1 ≤ r) (hd : r ≤ d) (hk : k ≤ r) (p : ℕ) :
    Borel r (sizeB r d k + p) (stairs r d k p) where
  down := by
    intro a b h hb
    rw [mem_stairs hr hk] at hb ⊢
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    unfold level at *
    split_ifs at * <;> omega
  move := by
    intro a i j hij h
    rw [mem_stairs hr hk] at h ⊢
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals simp [e,level] at h ⊢; split_ifs at * <;> omega
  stop := by rw [mem_stairs hr hk]; simp; omega
  earlier n hn := by rw [mem_stairs hr hk]; simp [level]; split_ifs <;> omega
  size := by
    have h1 : Disjoint (slab r d) (layer k d) := by
      apply disjoint_left.mpr
      intro a ha hb
      rw [mem_slab] at ha
      rw [layer_mem] at hb
      omega
    have h2 : Disjoint (slab r d ∪ layer k d) (tailZ (level d k 0) p) := by
      apply disjoint_left.mpr
      intro a ha hb
      rw [mem_union,mem_slab,layer_mem] at ha
      rw [mem_tailZ] at hb
      unfold level at hb
      split_ifs at hb <;> omega
    have inj : Function.Injective (fun i => exp3 0 0 (level d k 0+i)) := by
      intro a b h
      have hh := DFunLike.congr_fun h 2
      simpa using hh
    rw [stairs,card_union_of_disjoint h2,card_union_of_disjoint h1,tailZ,
      card_image_of_injective _ inj,card_range]
    rfl

abbrev Border (r d k : ℕ) := Σ i : Fin r, Fin (level d k i.val - i.val)

theorem border_count (hd : r ≤ d) (hk : k ≤ r) :
    Fintype.card (Border r d k) = widthSum r d + k := by
  unfold Border widthSum Rim
  rw [Fintype.card_sigma,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have he (i : Fin r) : level d k i.val - i.val =
      d - i.val + (if i.val < k then 1 else 0) := by
    unfold level; split_ifs <;> omega
  simp_rw [he]
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0)]
  have h : (range r).filter (fun i => i < k) = range k := by
    ext; simp; omega
  rw [← sum_filter,h,sum_const,card_range,smul_eq_mul,mul_one]
end Hilbert
