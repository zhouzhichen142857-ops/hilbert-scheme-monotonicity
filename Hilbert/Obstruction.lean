import Hilbert.Centralizer
/-! A rank formula for the cost of lifting commuting pairs to triples. -/
noncomputable section
namespace Hilbert
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem trace_surj : Function.Surjective (tracePair V) := by
  have he : finrank ℂ (E V) = finrank ℂ (Dual ℂ (E V)) := by
    change _ = finrank ℂ (E V →ₗ[ℂ] ℂ)
    rw [finrank_linearMap ℂ ℂ (E V) ℂ,finrank_self,mul_one]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro F h
  exact trace_zero F (fun G => DFunLike.congr_fun h G)

omit [FiniteDimensional ℂ V] in
theorem trace_cancels {F Y : E V} (h : F * Y = Y * F) (G : E V) :
    LinearMap.trace ℂ V (F * (Y * G - G * Y)) = 0 := by
  rw [mul_sub,← mul_assoc,← mul_assoc,map_sub,LinearMap.trace_mul_cycle ℂ F G Y,
    h, sub_self]

theorem pair_exact (Y Z : E V) :
    finrank ℂ (LinearMap.ker (diff Y Z)) = finrank ℂ (E V) + finrank ℂ (central Y Z) := by
  refine le_antisymm (pair_estimate Y Z) ?_
  let d := diff Y Z
  let b := d.dualMap.comp (tracePair V)
  have hsub : central Y Z ≤ LinearMap.ker b := by
    intro F h
    obtain ⟨hy,hz⟩ := (central_iff _ _ _).mp h
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    rintro ⟨G,H⟩
    change LinearMap.trace ℂ V (F * diff Y Z (G,H)) = 0
    rw [diff_apply,mul_sub,map_sub,trace_cancels hy,trace_cancels hz,sub_zero]
  have h₁ := Submodule.finrank_mono hsub
  have h₂ : finrank ℂ (LinearMap.range b) = finrank ℂ (LinearMap.range d) := by
    unfold b
    rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr trace_surj),LinearMap.finrank_range_dualMap_eq_finrank_range]
  have h₃ := b.finrank_range_add_finrank_ker
  have h₄ := d.finrank_range_add_finrank_ker
  rw [finrank_prod] at h₄
  change _ ≤ finrank ℂ (LinearMap.ker d)
  omega

variable (I : Ideal R)
abbrev Cycles := LinearMap.ker (diff (mult I 1) (mult I 2))
def boundary := (adOp (mult I 1)).prod (adOp (mult I 2))
def action : Cycles I →ₗ[ℂ] (E (A I) × E (A I)) :=
  ((adOp (mult I 0)).prodMap (adOp (mult I 0))).domRestrict _
def obstruction := (LinearMap.range (boundary I)).mkQ.comp (action I)

theorem obstruction_zero (D : Cycles I) : D ∈ LinearMap.ker (obstruction I) ↔
    ∃ W : E (A I), adOp (mult I 1) W = adOp (mult I 0) D.val.1 ∧
                   adOp (mult I 2) W = adOp (mult I 0) D.val.2 := by
  rw [LinearMap.mem_ker,obstruction,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  apply exists_congr
  intro W
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

theorem triple_iff (D : Triple I) :
    D ∈ Solutions I ↔
      (adOp (mult I 1) (D 0) = adOp (mult I 0) (D 1) ∧
       adOp (mult I 2) (D 0) = adOp (mult I 0) (D 2) ∧
       diff (mult I 1) (mult I 2) (D 1,D 2) = 0) := by
  have h (i j : Fin 3) : diff (mult I i) (mult I j) (D i,D j) = 0 ↔
      adOp (mult I i) (D j) = adOp (mult I j) (D i) := sub_eq_zero
  rw [solution_iff,h 1 2]
  simp only [h]
  constructor
  · exact fun H => ⟨H 1 0,H 2 0,H 1 2⟩
  rintro ⟨a,b,c⟩ i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

theorem obstruction_ker :
    LinearMap.ker (obstruction I) = LinearMap.range (forgetX I) := by
  ext D
  rw [obstruction_zero]
  constructor
  · rintro ⟨W,hy,hz⟩
    have h : ![W,D.val.1,D.val.2] ∈ Solutions I :=
      (triple_iff I _).mpr ⟨hy,hz, LinearMap.mem_ker.mp D.property⟩
    exact ⟨⟨_,h⟩,rfl⟩
  · rintro ⟨W,rfl⟩
    have h := (triple_iff I _).mp W.property
    exact ⟨W.val 0,h.1,h.2.1⟩

theorem forget_dimension [FiniteDimensional ℂ (A I)] :
    finrank ℂ (LinearMap.ker (forgetX I)) = finrank ℂ (PlaneEnd I) := by
  let v : LinearMap.ker (forgetX I) →ₗ[ℂ] PlaneEnd I :=
    ⟨⟨fun D => ⟨D.val.val 0,central_x I D⟩, by intros; rfl⟩, by intros; rfl⟩
  have hv : Function.Injective v := by
    apply (injective_iff_map_eq_zero _).mpr
    intro D h
    obtain ⟨h1,h2⟩ := noPair I D.property
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg Subtype.val h
    · exact h1
    · exact h2
  have hs : Function.Surjective v := by
    intro F
    have he : adOp (mult I 1) F.val = 0 ∧ adOp (mult I 2) F.val = 0 :=
      ⟨congrArg Prod.fst (LinearMap.mem_ker.mp F.property),
       congrArg Prod.snd (LinearMap.mem_ker.mp F.property)⟩
    have ht : ![F.val,0,0] ∈ Solutions I := by
      apply (triple_iff I _).mpr
      change adOp (mult I 1) F.val = adOp (mult I 0) 0 ∧
        adOp (mult I 2) F.val = adOp (mult I 0) 0 ∧ diff (mult I 1) (mult I 2) (0,0) = 0
      simp [he.1,he.2,diff_apply]
    have hz : (⟨_,ht⟩ : Solutions I) ∈ LinearMap.ker (forgetX I) := by
      apply LinearMap.mem_ker.mpr
      rfl
    exact ⟨⟨_,hz⟩,rfl⟩
  exact (LinearEquiv.ofBijective v ⟨hv,hs⟩).finrank_eq

theorem tangent_obstruction [FiniteDimensional ℂ (A I)] :
    T I + finrank ℂ (LinearMap.range (obstruction I)) =
      finrank ℂ (A I) + 2 * finrank ℂ (PlaneEnd I) := by
  have h := (obstruction I).finrank_range_add_finrank_ker
  rw [obstruction_ker] at h
  have h' := (forgetX I).finrank_range_add_finrank_ker
  rw [forget_dimension] at h'
  have hp := pair_exact (mult I 1) (mult I 2)
  have ht := tangent_formula I
  have he : finrank ℂ (E (A I)) = finrank ℂ (A I) * finrank ℂ (A I) :=
    finrank_linearMap ℂ ℂ (A I) (A I)
  rw [he] at hp
  unfold Cycles at h
  unfold PlaneEnd at *
  omega
end Hilbert
