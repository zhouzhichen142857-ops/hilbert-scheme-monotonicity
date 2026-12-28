import Hilbert.Shape
/-! Colength of an arbitrary finite order ideal of monomials. -/
noncomputable section
namespace Hilbert
open MvPolynomial Module
abbrev Down (U : Finset Exp) := ∀ a b : Exp, a ≤ b → b ∈ U → a ∈ U
def outside (U : Finset Exp) : Ideal R := Ideal.span (mon '' {a | a ∉ U})
variable {U : Finset Exp} {I : Ideal R} {m l : ℕ}

theorem outside_mem (h : Down U) (p : R) :
    p ∈ outside U ↔ ∀ a ∈ p.support, a ∉ U := by
  unfold outside mon
  rw [mem_ideal_span_monomial_image]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  exact ⟨fun ⟨b,hb,hle⟩ ha => hb (h b a hle ha), fun ha => ⟨a,ha,le_rfl⟩⟩

theorem outside_mon (h : Down U) (a : Exp) :
    mon a ∈ outside U ↔ a ∉ U := by
  rw [outside_mem h]
  simp [mon,support_monomial]

def projection (U : Finset Exp) : R →ₗ[ℂ] (U → ℂ) :=
  LinearMap.pi fun i => lcoeff ℂ i.val

theorem proj_zero (p : R) :
    projection U p = 0 ↔ ∀ a ∈ p.support, a ∉ U := by
  constructor
  · intro h a ha hu
    exact (mem_support_iff.mp ha) (congrFun h ⟨a,hu⟩)
  · intro h
    funext i
    change coeff i.val p = 0
    by_contra hne
    exact h i.val (mem_support_iff.mpr hne) i.property

theorem proj_surj (U : Finset Exp) : Function.Surjective (projection U) := by
  intro f
  have hc (i j : U) : projection U (mon i.val) j = if i = j then 1 else 0 := by
    change coeff j.val (monomial i.val 1) = _
    simp [coeff_monomial, Subtype.val_inj]
  refine ⟨∑ i : U, f i • mon i.val, ?_⟩
  funext j
  simp [map_sum, Finset.sum_apply, hc]

def coordinates (h : Down U) : A (outside U) →ₗ[ℂ] (U → ℂ) :=
  ((outside U).restrictScalars ℂ).liftQ (projection U)
    (fun p hp => (proj_zero p).mpr ((outside_mem h p).mp hp))

theorem coord_bij (h : Down U) : Function.Bijective (coordinates h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨p,rfl⟩ := q_surj _ a
    exact (q_eq _ _).mpr ((outside_mem h p).mpr ((proj_zero p).mp ha))
  · intro f
    obtain ⟨p,hp⟩ := proj_surj U f
    exact ⟨q (outside U) p,hp⟩

theorem colength (h : Down U) : finrank ℂ (A (outside U)) = U.card := by
  rw [(LinearEquiv.ofBijective _ (coord_bij h)).finrank_eq,finrank_pi,Fintype.card_coe]

theorem standard_bound (hi : InClass m l I) (hs : ∀ a ∈ U, mon a ∉ I) :
    U.card ≤ l := by
  letI := hi.finite
  let g : A I →ₗ[ℂ] (U → ℂ) :=
    (I.restrictScalars ℂ).liftQ (projection U)
      (fun p hp => (proj_zero p).mpr (fun a ha hu => hs a hu (hi.monomial p hp a ha)))
  have hg : Function.Surjective g := by
    intro f
    obtain ⟨p,hp⟩ := proj_surj U f
    exact ⟨q I p,hp⟩
  have hb := g.finrank_range_le
  rwa [LinearMap.range_eq_top.mpr hg, finrank_top, finrank_pi, Fintype.card_coe,hi.length] at hb
end Hilbert
