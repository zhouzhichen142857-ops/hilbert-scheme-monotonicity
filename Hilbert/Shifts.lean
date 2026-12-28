import Hilbert.Borel
/-! Pure finite shift matrices. The row indexed by a has a 1 in column
a - eᵢ if aᵢ ≠ 0 and is zero otherwise. -/
noncomputable section
namespace Hilbert
open MvPolynomial Module
abbrev Space (U : Finset Exp) := U → ℂ
variable {U : Finset Exp}

def prev (h : Down U) (i : Fin 3) (a : U) : U :=
  ⟨a.val - e i, h _ _ tsub_le_self a.property⟩

def shift (h : Down U) (i : Fin 3) : E (Space U) where
  toFun f a := if i ∈ a.val.support then f (prev h i a) else 0
  map_add' f g := by
    funext a
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    funext a
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

def shiftEquations (h : Down U) :
    (Fin 3 → E (Space U)) →ₗ[ℂ] (Fin 3 → Fin 3 → E (Space U)) :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (diff (shift h i) (shift h j)).comp ((LinearMap.proj i).prod (LinearMap.proj j))

def shiftRank (h : Down U) := finrank ℂ (LinearMap.range (shiftEquations h))

def basisChange (h : Down U) : A (outside U) ≃ₗ[ℂ] Space U :=
  LinearEquiv.ofBijective _ (coord_bij h)

theorem intertwine (h : Down U) (i : Fin 3) (v : A (outside U)) :
    basisChange h (mult (outside U) i v) = shift h i (basisChange h v) := by
  obtain ⟨p,rfl⟩ := q_surj _ v
  change basisChange h (q (outside U) (X i) * q (outside U) p) = _
  rw [← map_mul (q (outside U))]
  funext a
  exact coeff_X_mul' a.val i p

theorem conj_shift (h : Down U) (i : Fin 3) :
    (basisChange h).conj (mult (outside U) i) = shift h i := by
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.conj_apply_apply,intertwine,LinearEquiv.apply_symm_apply]

theorem conj_comp {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    (b : V ≃ₗ[ℂ] W) (F G : E V) : b.conj (F * G) = b.conj F * b.conj G := by
  apply LinearMap.ext
  intro v
  simp only [LinearEquiv.conj_apply_apply,Module.End.mul_apply,LinearEquiv.symm_apply_apply]

def onInputs (h : Down U) : Triple (outside U) ≃ₗ[ℂ] (Fin 3 → E (Space U)) :=
  LinearEquiv.piCongrRight fun _ => (basisChange h).conj

def onOutputs (h : Down U) : (Fin 3 → Fin 3 → E (A (outside U))) ≃ₗ[ℂ]
    (Fin 3 → Fin 3 → E (Space U)) :=
  LinearEquiv.piCongrRight fun _ => LinearEquiv.piCongrRight fun _ => (basisChange h).conj

theorem transport (h : Down U) (D : Triple (outside U)) :
    onOutputs h (equations (outside U) D) = shiftEquations h (onInputs h D) := by
  funext i j
  change (basisChange h).conj
    (diff (mult (outside U) i) (mult (outside U) j) (D i,D j)) =
    diff (shift h i) (shift h j) ((basisChange h).conj (D i),(basisChange h).conj (D j))
  simp only [diff_apply, map_sub, conj_comp, conj_shift]

theorem rank_eq (h : Down U) :
    finrank ℂ (LinearMap.range (equations (outside U))) = shiftRank h := by
  unfold shiftRank
  have hr : Submodule.map (onOutputs h).toLinearMap
      (LinearMap.range (equations (outside U))) = LinearMap.range (shiftEquations h) := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨_,⟨D,rfl⟩,rfl⟩
      exact ⟨onInputs h D,(transport h D).symm⟩
    · rintro ⟨F,rfl⟩
      obtain ⟨D,rfl⟩ := (onInputs h).surjective F
      exact ⟨_,⟨D,rfl⟩,transport h D⟩
  exact ((onOutputs h).ofSubmodules _ _ hr).finrank_eq

def StaircaseStep (m l : ℕ) : Prop :=
  ∀ (U : Finset Exp) (hu : Borel m l U),
    ∃ (V : Finset Exp) (hv : Borel (m+1) l V), shiftRank hv.down < shiftRank hu.down

theorem staircase_iff (m l : ℕ) : RankStep m l ↔ StaircaseStep m l := by
  constructor
  · intro h U hu
    obtain ⟨J,hj,lt⟩ := h _ hu.ideal
    obtain ⟨V,hv,rfl⟩ := extract hj
    exact ⟨V,hv,by rwa [← rank_eq,← rank_eq]⟩
  · intro h I hi
    obtain ⟨U,hu,rfl⟩ := extract hi
    obtain ⟨V,hv,lt⟩ := h U hu
    exact ⟨outside V,hv.ideal,by rwa [rank_eq hv.down,rank_eq hu.down]⟩

theorem main_reduction : MaximumConjecture ↔
    ∀ m l : ℕ, 2 ≤ m → (m+1)*(m+2)*(m+3) ≤ 6*l → StaircaseStep m l := by
  simp only [exact_reduction, staircase_iff]
end Hilbert
