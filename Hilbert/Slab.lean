import Hilbert.Borel
/-! Truncate the degree simplex at the pure power x^r. The z-axis
extension fills any gap before the next simplex. -/
noncomputable section
namespace Hilbert
open Finset Hook

def slab (r d : ℕ) : Finset Exp := (simplex d).filter (fun a => a 0 < r)
def vol (r d : ℕ) := (slab r d).card
def filled (r d p : ℕ) := slab r d ∪ tailZ d p

theorem mem_slab (a : Exp) (r d : ℕ) : a ∈ slab r d ↔
    a 0 + a 1 + a 2 < d ∧ a 0 < r := by
  rw [slab,mem_filter,mem_simplex]

theorem mem_filled (a : Exp) (r d p : ℕ) : a ∈ filled r d p ↔
    (a 0 + a 1 + a 2 < d ∧ a 0 < r) ∨
    (a 0 = 0 ∧ a 1 = 0 ∧ d ≤ a 2 ∧ a 2 < d+p) := by
  rw [filled,mem_union,mem_slab,mem_tailZ]

theorem vol_formula {r d : ℕ} (hr : r ≤ d) :
    6*vol r d + (d-r)*(d-r+1)*(d-r+2) = d*(d+1)*(d+2) := by
  let t (a : Exp) := a + Finsupp.single (0:Fin 3) r
  have ht : Function.Injective t := fun _ _ h => add_right_cancel h
  have hmem (a : Exp) : a ∈ (simplex (d-r)).image t ↔
      a 0 + a 1 + a 2 < d ∧ r ≤ a 0 := by
    rw [mem_image]
    constructor
    · rintro ⟨b,h,rfl⟩
      rw [mem_simplex] at h
      simp [t]
      omega
    · rintro ⟨hb,hc⟩
      refine ⟨exp3 (a 0-r) (a 1) (a 2), ?_, ?_⟩
      · rw [mem_simplex]
        simp
        omega
      · apply Finsupp.ext
        intro i
        fin_cases i <;> simp [t]; omega
  have he : simplex d = slab r d ∪ (simplex (d-r)).image t := by
    ext a
    rw [mem_union,hmem,mem_slab,mem_simplex]
    omega
  have hd : Disjoint (slab r d) ((simplex (d-r)).image t) := by
    apply disjoint_left.mpr
    intro a ha hb
    rw [mem_slab] at ha
    rw [hmem] at hb
    omega
  rw [← count_simplex (d-r), ← count_simplex d, he, card_union_of_disjoint hd,
    card_image_of_injective _ ht, mul_add]
  rfl

theorem filled_size (r d p : ℕ) : (filled r d p).card = vol r d + p := by
  have hd : Disjoint (slab r d) (tailZ d p) := by
    rw [disjoint_left]
    intro a h g
    rw [mem_slab] at h
    rw [mem_tailZ] at g
    omega
  have inj : Function.Injective (fun i => exp3 0 0 (d+i)) := by
    intro a b h
    have hh := DFunLike.congr_fun h 2
    simpa using hh
  rw [filled,card_union_of_disjoint hd,tailZ,card_image_of_injective _ inj,card_range]
  rfl

theorem filled_borel {r d : ℕ} (hr : 1 ≤ r) (hd : r ≤ d) (p : ℕ) :
    Borel r (vol r d+p) (filled r d p) where
  down := by
    intro a b h hb
    rw [mem_filled] at hb ⊢
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    omega
  move := by
    intro a i j hij h
    rw [mem_filled] at h ⊢
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals simp [e] at h ⊢; omega
  stop := by rw [mem_filled]; simp; omega
  earlier k hk := by rw [mem_filled]; simp; omega
  size := filled_size r d p

theorem next_block {r b l : ℕ} (hr : 1 ≤ r) (hl : vol r b ≤ l) :
    ∃ d : ℕ, b ≤ d ∧ vol r d ≤ l ∧ l < vol r (d+1) := by
  have hb (d : ℕ) : d ≤ vol r d := by
    let f (i : ℕ) := exp3 0 0 i
    have hi : Function.Injective f := fun _ _ h => DFunLike.congr_fun h 2
    have hs : (range d).image f ⊆ slab r d := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [mem_slab]
      simp [f,mem_range.mp hi]; omega
    have h := card_le_card hs
    rwa [card_image_of_injective _ hi,card_range] at h
  have he : ∃ k : ℕ, l < vol r (b+k) := ⟨l+1,by have := hb (b+(l+1)); omega⟩
  have hk := Nat.find_spec he
  generalize hq : Nat.find he = j at hk
  cases j with
  | zero => simp at hk; omega
  | succ k =>
    have h := Nat.find_min he (show k < Nat.find he by omega)
    exact ⟨b+k, by omega, le_of_not_gt h, by rwa [Nat.add_assoc]⟩
end Hilbert
