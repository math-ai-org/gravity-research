module
public import Gravity.ClockWaveConfiguration

/-! Weak closure fixes the same coefficient in the off-shell bracket,
the normal-frame wave equations and the normalized configuration rates. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open Filter Topology Set MeasureTheory
open scoped ContDiff
namespace Waves
open ClockRecursion.Potential (upper volumeAt)

def measured (f : X → ℝ) (b c U : ℝ) : Energy :=
  fun h p l k s w =>
    let u := base (1+h) (1-h)
    volumeAt u * (f (frameMom h p s) + U +
      Jet.potential b c 0 (upper u) (plane (1+h) (1-h) l (-l) k (-k) w))

theorem measuredLimit {Ω : Set X} {f : X → ℝ} {A Z b c U : ℝ}
    (op : IsOpen Ω) (zero : 0 ∈ Ω)
    (law : ∀ v ∈ Ω, f v = f 0 + kinetic A Z v) :
    expands (measured f b c U) (second A Z b c (f 0 + U)) := by
  intro h p l k s w
  apply (quadraticLimit op zero law h p l k s w).congr'
  have r : ContinuousAt (fun t : ℝ => 1+t*h) 0 := by fun_prop
  have d : ContinuousAt (fun t : ℝ => 1-t*h) 0 := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds (r.eventually (lt_mem_nhds (by simp : 0 < 1+0*h))),
    mem_nhdsWithin_of_mem_nhds (d.eventually (lt_mem_nhds (by simp : 0 < 1-0*h)))] with t a z
  change 0 < 1+t*h at a
  change 0 < 1-t*h at z
  have a0 : 0 < (1:ℝ)+0 := by norm_num
  have z0 : 0 < (1:ℝ)-0 := by norm_num
  simp only [measured,volumeBase a z,upperBase a.ne' z.ne',volumeBase a0 z0,
    upperBase a0.ne' z0.ne',energy,radius]

theorem unique {E Q Q' : Energy} (q : expands E Q) (r : expands E Q') : Q = Q' := by
  funext h p l k s w
  exact tendsto_nhds_unique (q h p l k s w) (r h p l k s w)
end Waves

theorem clockLaw {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (hc : c ≠ 0)
    (weak : ∀ q : Chart, q.solution Ω f b c e U →
      ∃ r, ∀ N M,
      test q.patch N → test q.patch M → q.functionalPair f b c e r N M = 0)
    (live : ∃ q : Chart, q.solution Ω f b c e U ∧ V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ Ω, f x = f 0 + kinetic A Z x) ∧
      (∀ (q : Chart) (g : Chart.Metric) (φ : Patch → ℝ),
        (∀ x ∈ q.patch, q.geometric g φ x) → (∀ x ∈ q.patch, q.mom x ∈ Ω) →
        ∀ r N M, test q.patch N → test q.patch M →
          q.functionalPair f b c e r N M = b*A * ∫ x, q.spatial φ (Y N M) x) ∧
      (∀ h p s v t : ℝ, |h| < 1 →
        2 * Waves.radius h * (Waves.frameMom h p s 1 * (v/(1+h)) +
          Waves.frameMom h p s 2 * (-v/(1-h))) +
          Waves.radius h * Waves.frameMom h p s 6 * t = p*v + s*t) ∧
      (∃ Q, Waves.expands (Waves.measured f b c U) Q ∧
        Waves.propagates Q (b*A) (A*(f 0 + U)/2) ∧
        ∀ E, Waves.expands (Waves.measured f b c U) E ↔ E = Q) ∧
      (0 < Z → c < 0 → 0 < b*A ∧ (0 < A → 0 < b) ∧ Real.sqrt (b*A)^2 = b*A ∧
        ∀ (q : Chart) (g : Chart.Metric) (φ : Patch → ℝ), q.geometric g φ q.origin →
          ∀ r N M, test q.patch N → test q.patch M → ∀ v ∈ Ω,
          (∀ i j, HasDerivAt
            (fun t : ℝ => q.pulse f b c (Real.sqrt (b*A)) r N M (v + t • Chart.metricDirection i j))
            (partialD i (Y N M j) q.origin + partialD j (Y N M i) q.origin) 0) ∧
          HasDerivAt (fun t : ℝ => q.pulse f b c (Real.sqrt (b*A)) r N M (v + t • axis 6))
            (∑ i, q.raised φ q.origin i * Y N M i q.origin) 0) := by
  obtain ⟨he,hb,A,Z,ha,hz',balance,law,shift,sign⟩ :=
    fromFunctional op con hz reg even nd hc weak live
  refine ⟨he,hb,A,Z,ha,hz',balance,law,shift,?_,?_,?_⟩
  · exact fun _ _ _ _ _ h => Waves.canonicalPair (Waves.positive h).ne' _ _
  · have v := Waves.measuredLimit (b := b) (c := c) (U := U) op hz law
    exact ⟨_,v,Waves.motion balance _,fun _ => ⟨fun h => Waves.unique h v,fun e => e.symm ▸ v⟩⟩
  intro z c'
  obtain ⟨a,h,l⟩ := sign z c'
  refine ⟨a,h,l,?_⟩
  intro q g φ geom r N M n m v hv
  have d := q.pulseRate op balance law a hv geom r n m
  constructor
  · intro i j
    simpa only [Chart.metricRead] using d (Chart.metricDirection i j)
  simpa only [Chart.scalarRead] using d (axis 6)

end Gravity.ClockKinetic
