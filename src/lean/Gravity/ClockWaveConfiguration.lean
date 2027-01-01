module
public import Gravity.ClockWaveUnit

/-! The pointwise configuration reading at the center of a normal
frame. The normalization is applied before differentiation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Chart
open Filter Topology Set MeasureTheory
open scoped ContDiff
variable (q : Chart) {A Z b c : ℝ} {Ω : Set X} {f : X → ℝ}
  {N M φ : Patch → ℝ} {g : Metric}

def pulse (f : X → ℝ) (b c speed : ℝ) (r : q.Frames) (N M : Patch → ℝ) (v : X) :=
  (q.atMomentum v).scaledPair f b c speed (q.vary r v) N M q.origin

theorem centerRate (φ : Patch → ℝ) (W : I → Patch → ℝ) (v w : X) :
    HasDerivAt (fun t : ℝ => (q.atMomentum (v + t • w)).spatial φ W q.origin)
      ((q.atMomentum w).spatial φ W q.origin) 0 := by
  have e (t : ℝ) : (q.atMomentum (v + t • w)).spatial φ W q.origin =
      (q.atMomentum v).spatial φ W q.origin + t*(q.atMomentum w).spatial φ W q.origin := by
    simp only [spatialCenter,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  simp_rw [e]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ((q.atMomentum w).spatial φ W q.origin)).const_add
    ((q.atMomentum v).spatial φ W q.origin))

theorem pulseRate (op : IsOpen Ω) (balance : b*A = -2*c*Z)
    (law : ∀ z ∈ Ω, f z = f 0 + kinetic A Z z) (pos : 0 < b*A)
    {v : X} (hv : v ∈ Ω) (a : q.geometric g φ q.origin)
    (r : q.Frames) (n : test q.patch N) (m : test q.patch M) (w : X) :
    HasDerivAt (fun t : ℝ => q.pulse f b c (Real.sqrt (b*A)) r N M (v+t • w))
      ((q.atMomentum w).spatial φ (Y N M) q.origin) 0 := by
  apply (q.centerRate φ _ v w).congr_of_eventuallyEq
  have t : Tendsto (fun s : ℝ => v + s • w) (𝓝 0) (𝓝 v) := by
    have h : Continuous (fun s : ℝ => v + s • w) := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [t.eventually (op.eventually_mem hv)] with y hy
  exact (q.atMomentum (v+y • w)).unitSpeed op balance law pos
    (x := q.origin) hy (g := g) (φ := φ) a (q.vary _ _) n m

def metricDirection (i j : I) : X := (if i = j then (1:ℝ) else 1/2) • axis (slot i j)

theorem metricRead (φ : Patch → ℝ) (W : I → Patch → ℝ) (i j : I) :
    (q.atMomentum (metricDirection i j)).spatial φ W q.origin =
      partialD i (W j) q.origin + partialD j (W i) q.origin := by
  rw [spatialCenter]
  fin_cases i <;> fin_cases j <;>
    simp [metricDirection,axis,Pi.single_apply,slot,Fin.sum_univ_three] <;> ring

theorem scalarRead (φ : Patch → ℝ) (W : I → Patch → ℝ) :
    (q.atMomentum (axis 6)).spatial φ W q.origin =
      ∑ i, q.raised φ q.origin i * W i q.origin := by
  rw [spatialCenter]
  have h := ClockRecursion.Potential.pureScalar
  have e (i j) : axis 6 (slot i j) = 0 := congrFun (congrFun h i) j
  have o : axis 6 6 = 1 := by simp [axis]
  simp [e,o]

end Gravity.ClockKinetic.Chart
