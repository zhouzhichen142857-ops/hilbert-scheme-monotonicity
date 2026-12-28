import Hilbert.Shape
import Mathlib.Tactic.Ring

noncomputable section
namespace Hilbert
open Finset Hook

abbrev Flags := (Σ _ : ℕ, Σ _ : ℕ, ℕ)
def flags (m : ℕ) : Finset Flags :=
  (range m).sigma (fun i => (range (i+1)).sigma fun j => range (j+1))
def decode (u : Flags) : Exp := exp3 u.2.2 (u.2.1 - u.2.2) (u.1 - u.2.1)
def simplex (m : ℕ) : Finset Exp := (flags m).image decode
def tailZ (m p : ℕ) : Finset Exp := (range p).image (fun i => exp3 0 0 (m+i))
def padded (m p : ℕ) : Finset Exp := simplex m ∪ tailZ m p

theorem exp_eq (a : Exp) : exp3 (a 0) (a 1) (a 2) = a := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> rfl

theorem mem_simplex (a : Exp) (m : ℕ) : a ∈ simplex m ↔ a 0 + a 1 + a 2 < m := by
  rw [simplex, mem_image]
  constructor
  · rintro ⟨⟨i,j,k⟩,h,rfl⟩
    simp [flags] at h
    simp [decode]
    omega
  · intro h
    refine ⟨⟨a 0+a 1+a 2,a 0+a 1,a 0⟩, ?_, ?_⟩
    · simp [flags]; omega
    · simp [decode,exp_eq]

theorem mem_tailZ (a : Exp) (m p : ℕ) :
    a ∈ tailZ m p ↔ a 0 = 0 ∧ a 1 = 0 ∧ m ≤ a 2 ∧ a 2 < m+p := by
  rw [tailZ,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp at hi
    simp [hi]
  · rintro ⟨h,k,s,t⟩
    refine ⟨a 2-m, mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le s]
    simpa only [h,k] using exp_eq a

theorem mem_padded (a : Exp) (m p : ℕ) : a ∈ padded m p ↔
    a 0 + a 1 + a 2 < m ∨ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 < m+p) := by
  rw [padded, mem_union, mem_simplex, mem_tailZ]
  omega

theorem count_flags (m : ℕ) : 6*(flags m).card = m*(m+1)*(m+2) := by
  have tri (n : ℕ) : 2 * (∑ j ∈ range n, (j+1)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  simp only [flags,card_sigma,card_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have h := tri (m+1)
    linarith

theorem count_simplex (m : ℕ) : 6*(simplex m).card = m*(m+1)*(m+2) := by
  unfold simplex
  suffices h : Set.InjOn decode ↑(flags m) by
    rw [card_image_iff.mpr h,count_flags]
  rintro ⟨i,j,k⟩ h ⟨u,v,w⟩ g he
  simp [flags] at h g
  have h₀ := DFunLike.congr_fun he 0
  have h₁ := DFunLike.congr_fun he 1
  have h₂ := DFunLike.congr_fun he 2
  simp [decode] at h₀ h₁ h₂
  have h₃ : j = v := by omega
  have h₄ : i = u := by omega
  subst i j k
  rfl

theorem count_padded (m p : ℕ) : (padded m p).card = (simplex m).card + p := by
  have hd : Disjoint (simplex m) (tailZ m p) := by
    rw [disjoint_left]
    intro a h g
    rw [mem_simplex] at h
    rw [mem_tailZ] at g
    omega
  have inj : Function.Injective (fun i => exp3 0 0 (m+i)) := by
    intro a b h
    have hh := DFunLike.congr_fun h 2
    simpa using hh
  rw [padded, card_union_of_disjoint hd,tailZ,card_image_of_injective _ inj,card_range]
end Hilbert
