module
public import Gravity.TorusEnergyScale

/-! Compactness of the spacetime slab times the unit sphere of
the five wave variables supplies the uniform energy constant. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEnergyBound
open TorusPartial TorusBianchi TorusCarrier TorusPositive TorusEnergyScale
open TorusEnergyCurrent TorusBalance TorusCoordinateField TorusRecovery
open TorusSpacetime (Field)
open HarmonicJets (Index)
open Set
open scoped Matrix

abbrev Domain := Event × State
def quotient (X : Field) (q : Domain) := source X q.1 q.2 / energy (M X q.1) q.2

variable {I : Set ℝ} {X : Field} {p : Event} {N β}
  (a : SplitField I X N β) (t : p.1 ∈ I)
include a t

theorem positive {v : State} (nz : v ≠ 0) : 0 < energy (M X p) v :=
  TorusPositive.positive (a _ t p.2) (TorusTetrad.symmetry _) nz

theorem nonneg (v : State) : 0 ≤ energy (M X p) v := by
  by_cases e : v = 0
  · rw [e,energyZero]
  · exact (positive a t e).le

omit t in
theorem continuous (s : Region I X) (q : Domain) (h : q.1.1 ∈ I) (nz : q.2 ≠ 0) :
    ContinuousAt (quotient X) q := by
  have u (i j : Index) : ContinuousAt (fun y : Domain => M X y.1 i j) q :=
    ((TorusUniform.m s h i j).continuous q.1.2).comp (f := fun y : Domain => y.1) continuousAt_fst
  have l (i j k : Index) : ContinuousAt (fun y : Domain => diff i (m X j k) y.1) q :=
    (((TorusUniform.m s h j k).diff i).continuous q.1.2).comp (f := fun y : Domain => y.1) continuousAt_fst
  have d (i : Index) : ContinuousAt (fun y : Domain => dm X i y.1) q :=
    ((TorusUniform.dm s h i).continuous q.1.2).comp (f := fun y : Domain => y.1) continuousAt_fst
  have e (i : Index) : ContinuousAt (fun y : Domain => diff i (dm X i) y.1) q :=
    (((TorusUniform.dm s h i).diff i).continuous q.1.2).comp (f := fun y : Domain => y.1) continuousAt_fst
  refine ContinuousAt.div (f := fun y : Domain => source X y.1 y.2)
    (g := fun y => energy (M X y.1) y.2) ?_ ?_ (positive a (p := q.1) h nz).ne'
  · simp only [source,force,lower,first,Matrix.mulVec,dotProduct]
    fun_prop
  · simp only [energy,flux,Matrix.mulVec,dotProduct]
    fun_prop

omit t in
theorem bound (s : Region I X) {T : Slab} (j : T.closed ⊆ I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Event), p.1 ∈ T.closed → ∀ v : State,
      |source X p v| ≤ K * energy (M X p) v := by
  let S : Set Domain := (T.closed ×ˢ univ) ×ˢ Metric.sphere 0 1
  have compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_univ).prod (isCompact_sphere 0 1)
  have c : ContinuousOn (quotient X) S := by
    intro q h
    have y : ‖q.2‖ = 1 := by simpa [Metric.mem_sphere] using h.2
    exact (continuous a s q (j h.1.1) (norm_ne_zero_iff.mp (by rw [y]; exact one_ne_zero))).continuousWithinAt
  obtain ⟨K,k⟩ := compact.exists_bound_of_continuousOn c
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro p h v
  by_cases z : v = 0
  · simp [z,sourceZero,energyZero]
  have n := norm_pos_iff.mpr z
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr n
  have hs : ‖r • v‖ = 1 := by rw [norm_smul,Real.norm_of_nonneg hr.le,inv_mul_cancel₀ n.ne']
  have b := (k (p,r • v) (show (p,r • v) ∈ S from
    ⟨⟨h,mem_univ _⟩,by simpa [Metric.mem_sphere] using hs⟩)).trans (le_abs_self K)
  have e := positive a (p := p) (j h) z
  simp only [quotient,sourceScale,energyScale,Real.norm_eq_abs,abs_div,
    abs_mul,abs_of_pos e,abs_of_pos (sq_pos_of_pos hr)] at b
  rw [mul_div_mul_left _ _ (sq_pos_of_pos hr).ne'] at b
  exact (div_le_iff₀ e).mp b

end Gravity.TorusEnergyBound
