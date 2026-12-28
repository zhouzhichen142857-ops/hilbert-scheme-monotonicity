import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The ambient variables are ordered x, y, z, from earliest to latest. -/
noncomputable section
namespace Hilbert
open MvPolynomial Module
abbrev R := MvPolynomial (Fin 3) ℂ
abbrev Exp := Fin 3 →₀ ℕ
abbrev e (i : Fin 3) : Exp := Finsupp.single i 1
abbrev mon (a : Exp) : R := monomial a 1
abbrev A (I : Ideal R) := R ⧸ I
abbrev Tangent (I : Ideal R) := I →ₗ[R] A I
def T (I : Ideal R) := finrank ℂ (Tangent I)

structure InClass (m l : ℕ) (I : Ideal R) : Prop where
  monomial : ∀ f ∈ I, ∀ a ∈ f.support, mon a ∈ I
  stable : ∀ (a : Exp) (i j : Fin 3), i < j → mon (a + e j) ∈ I → mon (a + e i) ∈ I
  power : X (0 : Fin 3) ^ m ∈ I
  least : ∀ n < m, X (0 : Fin 3) ^ n ∉ I
  finite : FiniteDimensional ℂ (A I)
  length : finrank ℂ (A I) = l

/-- Every input is strictly beaten by some ideal of exponent one larger. -/
def Step (m l : ℕ) : Prop :=
  ∀ I : Ideal R, InClass m l I → ∃ J : Ideal R, InClass (m+1) l J ∧ T I < T J

def StrictMonotonicity : Prop :=
  ∀ m l : ℕ, 1 ≤ m → (m+1)*(m+2)*(m+3) ≤ 6*l → Step m l
end Hilbert
