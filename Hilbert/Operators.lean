import Hilbert.Bound
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! A commuting triple perturbed by D to first order acts on A ⊕ A. -/
noncomputable section
namespace Hilbert
open MvPolynomial Module

theorem commuting_eval {V : Type} [AddCommGroup V] [Module ℂ V]
    (Y : Fin 3 → E V) (hc : ∀ i j, Y i * Y j = Y j * Y i) :
    ∃ ρ : R →ₐ[ℂ] E V, ∀ i, ρ (X i) = Y i := by
  let S := Algebra.adjoin ℂ (Set.range Y)
  have h : ∀ a ∈ Set.range Y, ∀ b ∈ Set.range Y, a*b=b*a := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hc i j
  letI : CommRing S := Algebra.adjoinCommRingOfComm ℂ h
  let f : Fin 3 → S := fun i => ⟨Y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨S.val.comp (aeval f), ?_⟩
  intro i
  rw [AlgHom.comp_apply, aeval_X]
  rfl

abbrev Triple (I : Ideal R) := Fin 3 → E (A I)
def equations (I : Ideal R) : Triple I →ₗ[ℂ] (Fin 3 → Fin 3 → E (A I)) :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (diff (mult I i) (mult I j)).comp ((LinearMap.proj i).prod (LinearMap.proj j))

abbrev Solutions (I : Ideal R) := LinearMap.ker (equations I)
variable {I : Ideal R}

theorem solution_iff (D : Triple I) :
    D ∈ Solutions I ↔ ∀ i j, diff (mult I i) (mult I j) (D i,D j) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h i j => congrFun (congrFun h i) j,
    fun h => funext fun i => funext fun j => h i j⟩

def block (D : Triple I) (i : Fin 3) : E (A I × A I) :=
  (((D i).comp (LinearMap.snd ℂ _ _)) +
    (mult I i).comp (LinearMap.fst ℂ _ _)).prod
      ((mult I i).comp (LinearMap.snd ℂ _ _))

theorem block_apply (D : Triple I) (i : Fin 3) (v : A I × A I) :
    block D i v = (D i v.2 + q I (X i) * v.1, q I (X i) * v.2) := rfl

private theorem rearrange {B : Type} [AddCommGroup B] {a b c d : B}
    (h : b - c - (d - a) = 0) (z : B) : a + (b + z) = c + (d + z) := by
  apply sub_eq_zero.mp
  refine Eq.trans ?_ h
  abel

theorem block_comm (D : Solutions I) (i j : Fin 3) :
    block D.val i * block D.val j = block D.val j * block D.val i := by
  apply LinearMap.ext
  intro v
  have h := DFunLike.congr_fun ((solution_iff D.val).mp D.property i j) v.2
  change q I (X i) * D.val j v.2 - D.val j (q I (X i) * v.2) -
    (q I (X j) * D.val i v.2 - D.val i (q I (X j) * v.2)) = 0 at h
  simp only [Module.End.mul_apply, block_apply, mul_add]
  rw [mul_left_comm (q I (X i)) (q I (X j)) v.1, mul_left_comm (q I (X i)) (q I (X j)) v.2]
  exact Prod.ext (rearrange h _) rfl

theorem integrate (D : Solutions I) (a : A I) :
    ∃ ψ : R →ₗ[ℂ] A I, ψ 1 = a ∧
      ∀ (i : Fin 3) (p : R), ψ (X i * p) = D.val i (q I p) + q I (X i) * ψ p := by
  obtain ⟨ρ,hρ⟩ := commuting_eval (block D.val) (block_comm D)
  let g : R →ₗ[ℂ] A I × A I := (LinearMap.applyₗ (R := ℂ) (a,1)).comp ρ.toLinearMap
  have hg : g 1 = (a,1) := by
    change ρ 1 (a,1) = _
    rw [map_one]
    rfl
  have hk (i : Fin 3) (p : R) : g (X i * p) = block D.val i (g p) := by
    change ρ (X i * p) (a,1) = block D.val i (ρ p (a,1))
    rw [map_mul, hρ, Module.End.mul_apply]
  have hq (p : R) : (g p).2 = q I p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show (C c : R) = c • (1:R) by rw [smul_eq_C_mul, mul_one], map_smul,
        hg, map_smul, map_one]
      rfl
    | add p r hp hr => rw [map_add, Prod.snd_add, hp, hr, map_add]
    | mul_X p i hp => rw [mul_comm, hk, block_apply, map_mul (q I)]; exact congrArg _ hp
  refine ⟨(LinearMap.fst ℂ _ _).comp g, congrArg Prod.fst hg, ?_⟩
  intro i p
  change (g (X i * p)).1 = D.val i (q I p) + q I (X i) * (g p).1
  rw [hk, block_apply, hq]
end Hilbert
