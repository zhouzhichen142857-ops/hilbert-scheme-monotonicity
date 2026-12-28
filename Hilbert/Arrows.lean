import Hilbert.Shape
import Hilbert.Lift
/-! Free choices of images for six generators, with the compatibility proof on
all their monomial multiples. -/
noncomputable section
namespace Hilbert.Hook
open MvPolynomial
variable {n : ℕ}
abbrev varQ (n : ℕ) (i : Fin 3) : B n := q (J n) (X i)
abbrev Z (n : ℕ) := varQ n 2

structure Choices (n : ℕ) where
  f : ℕ → B n
  g : ℕ → B n
  soc : ∀ i j, varQ n i * f j = 0
  rad : ∀ i : Fin 3, i < 2 → ∀ j, varQ n i * g j = 0
  high : ∀ k, n-1 ≤ k → ∀ j, Z n ^ k * g j = 0

namespace Choices
variable (v : Choices n)

def W (x y t : ℕ) : B n :=
  if x+y = 0 then Z n ^ (t-n) * v.g 0
  else if x+y = 1 then Z n ^ (t-1) * v.g (x+1)
  else if x+y = 2 ∧ t = 0 then v.f x
  else 0

def w (a : Exp) := v.W (a 0) (a 1) (a 2)

theorem xy_kill (x y t : ℕ) (i : Fin 3) (hi : i < 2) :
    varQ n i * v.W x y t = 0 := by
  have hh (k j : ℕ) : varQ n i * (Z n ^ k * v.g j) = 0 := by
    rw [mul_left_comm, v.rad i hi, mul_zero]
  unfold W
  split_ifs <;> first | apply hh | apply v.soc | apply mul_zero

theorem xy_step (hn : 2 ≤ n) (x y t x' y' : ℕ) (he : x'+y' = x+y+1)
    (h : 2 ≤ x+y ∨ (1 ≤ x+y ∧ 1 ≤ t) ∨ n ≤ t) :
    v.W x' y' t = 0 := by
  unfold W
  split_ifs
  · omega
  · apply v.high; omega
  · omega
  · rfl

theorem z_step (hn : 2 ≤ n) (x y t : ℕ)
    (h : 2 ≤ x+y ∨ (1 ≤ x+y ∧ 1 ≤ t) ∨ n ≤ t) :
    v.W x y (t+1) = Z n * v.W x y t := by
  unfold W
  by_cases h0 : x+y = 0
  · rw [if_pos h0, if_pos h0, show t+1-n = t-n+1 by omega, pow_succ', mul_assoc]
  rw [if_neg h0, if_neg h0]
  by_cases h1 : x+y = 1
  · rw [if_pos h1, if_pos h1, show t+1-1 = t-1+1 by omega, pow_succ', mul_assoc]
  rw [if_neg h1, if_neg h1, if_neg (by omega : ¬(x+y = 2 ∧ t+1 = 0))]
  split
  · exact (v.soc 2 x).symm
  · exact (mul_zero _).symm

theorem shifts (hn : 2 ≤ n) (a : Exp) (ha : mon a ∈ J n) (i : Fin 3) :
    v.w (a + e i) = q (J n) (X i) * v.w a := by
  rw [mon_mem] at ha
  fin_cases i
  · change v.w (a + e 0) = varQ n 0 * v.W (a 0) (a 1) (a 2)
    rw [v.xy_kill _ _ _ _ (by decide)]
    simp [w,e]
    exact v.xy_step hn (a 0) (a 1) _ _ _ (by omega) ha
  · change v.w (a + e 1) = varQ n 1 * v.W (a 0) (a 1) (a 2)
    rw [v.xy_kill _ _ _ _ (by decide)]
    simp [w,e]
    exact v.xy_step hn (a 0) (a 1) _ _ _ (by omega) ha
  · change v.w (a + e 2) = Z n * v.W (a 0) (a 1) (a 2)
    simp [w,e]
    exact v.z_step hn _ _ _ ha

def tangent (hn : 2 ≤ n) : Tangent (J n) :=
  toTangent v.w (inClass hn).monomial (v.shifts hn)
end Choices

def quad (i : Fin 3) := exp3 i.val (2-i.val) 0
def long (n : ℕ) (i : Fin 3) := exp3 (i.val-1) (if i.val = 1 then 1 else 0)
  (if i.val = 0 then n else 1)

theorem quad_mem (i : Fin 3) : mon (quad i) ∈ J n := by
  rw [mon_mem]
  simp [quad, Big]
  omega

theorem long_mem (i : Fin 3) : mon (long n i) ∈ J n := by
  rw [mon_mem]
  fin_cases i <;> simp [long, Big]

theorem Choices.quad_val (v : Choices n) (hn : 2 ≤ n) (i : Fin 3) :
    v.tangent hn ⟨mon (quad i),quad_mem i⟩ = v.f i.val := by
  rw [Choices.tangent, tangent_mon]
  fin_cases i <;> simp [Choices.w, Choices.W, quad]

theorem Choices.long_val (v : Choices n) (hn : 2 ≤ n) (i : Fin 3) :
    v.tangent hn ⟨mon (long n i),long_mem i⟩ = v.g i.val := by
  rw [Choices.tangent, tangent_mon]
  fin_cases i <;> simp [Choices.w, Choices.W, long]
end Hilbert.Hook
