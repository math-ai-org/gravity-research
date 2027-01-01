module
public import Gravity.ClockOffMetric

/-! The scalar residual is minus the densitized divergence, also
away from solutions. The metric tests depend smoothly on the field. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockResidual
open HarmonicJets (Index Two)
open TorusPartial TorusSpacetime TorusJetDensity TorusJetCoefficients TorusMetricVariation
open TorusCoordinateField TorusDensitized TorusLocal TorusPalatini
open TorusCoordinates (Mat)
open TorusFirstVariation (localForm)
open TorusBlocks (put)
open TorusFrame (Components)
open TorusMetricFlux
open ClockSpatial (euler)
open ClockADM (chartAt)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology
variable {I : Set ℝ} {X : Field} {p : Event} {B κ : ℝ}
open TorusCurrent (fluxField)
open TorusWave (d Axis)
open TorusDisplacement (scalar)
open TorusGenerator (axis)
open TorusBalance (gradient divergence raise smoothRaise gradientSmooth)
open TorusParseval (Torus)
open Filter

theorem matter (a : chartAt X p.1) (B : ℝ) :
    euler B X p (TorusDisplacement.scalar 1) = -divergence X (gradient X) p := by
  obtain ⟨I,hi,t,h,g⟩ := a
  have s := TorusBianchi.region hi h g
  have e (i : Index) (q : Event) :
      raise X (gradient X) i q = fluxField X q.1 q.2 i := by
    change (M X q *ᵥ w X q) i = (vol (G X q) • ((G X q)⁻¹ *ᵥ w X q)) i
    rw [M,metricDensity,H,Matrix.smul_mulVec]; rfl
  have zero : localForm B X p.1 p.2 (put (some none) (TorusDisplacement.scalar 1)) = 0 :=
    TorusCurrent.source B (x := jet X p.1 p.2) (g _ t p.2)
  have dt : (fun r => localForm B X r p.2 (put none (TorusDisplacement.scalar 1))) =ᶠ[𝓝 p.1]
      fun r => -fluxField X r p.2 0 := by
    filter_upwards [hi.mem_nhds t] with r hr
    exact TorusCurrent.value B g hr p.2 0
  have ds (i : Axis) (y : Torus) :
      localForm B X p.1 y (put (d i) (TorusDisplacement.scalar 1)) = -fluxField X p.1 y i.succ :=
    TorusCurrent.value B g t y i.succ
  simp only [euler,zero,dt.deriv_eq,ds,deriv.fun_neg,Finset.sum_neg_distrib,← neg_add,sub_zero,
    divergence,diffAlong (smoothRaise s t (gradientSmooth s t) _),e]
  rw [Fin.sum_univ_succ]
  rfl

theorem admissible {Y : ℝ → Field} (a : chartAt (Y 0) p.1)
    (m : ContDiffAt ℝ ∞ (fun r => G (Y r) p) 0) (U : Mat) :
    DifferentiableAt ℝ (fun r => testAt (Y r) p U) 0 := by
  obtain ⟨I,_,t,_,g⟩ := ClockSpatial.region a
  have n : (G (Y 0) p).det < 0 := regular (x := J (Y 0) p) (g _ t p.2)
  have f := (smooth n).comp (f := fun r => G (Y r) p) 0 m
  have l := (smooth ((det n).trans_lt n)).fderiv_right (m := ∞) (by simp)
  have v : ContDiffAt ℝ ∞ (fun r => fderiv ℝ H (H (G (Y r) p)) U) 0 :=
    (l.comp (f := fun r => H (G (Y r) p)) 0 f).clm_apply contDiffAt_const
  exact pack.differentiableAt.comp 0 (v.differentiableAt (by simp))

end Gravity.ClockResidual
