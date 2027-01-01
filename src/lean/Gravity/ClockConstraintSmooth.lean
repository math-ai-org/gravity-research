module
public import Gravity.ClockLocalADM

/-! Regularity on an open neighbourhood of the entire slice. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLocal
open TorusModes TorusContinuous TorusGradient
open TorusParseval (Torus volume48)
open TorusLocal (Point sample extract)
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusJetDensity (base unpack)
open TorusCauchy (dx)
open TorusGraph (Slot)
open TorusADM (Spatial Split Shift space)
open TorusCoordinates (Mat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {s : ℕ} (h : 6 ≤ s)
open HarmonicJets (Index Vec)
open TorusSliceMatter (volume)
open TorusCanonical (lowered)
open ClockSlice (valid phaseData)
variable {p : Point} {N B : ℝ} {β : Shift} (a : Split (base p) N β) (nz : B ≠ 0)
open TorusInduced (intrinsic firstKind)
open TorusGauss (localTerm riemann)
variable {x : Phase} (r : valid (order h) x)
variable {y : Jet} (m : Split (base (y none)) N β)

theorem regular (h : 6 ≤ s) : IsOpen {x | valid (order h) x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have a : valid (order h) x := hx
  have k := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y z => ∃ n b, Split (TorusHamiltonian.metric (order h) y z) n b) (by
      intro z _
      obtain ⟨_,_,l⟩ := a z
      filter_upwards [(TorusSiteRead.jointMetric (order h)).continuousAt.eventually
        (TorusADMOpen.near l)] with p hp
      exact ⟨_,_,hp (TorusSiteRead.sym _ _ _)⟩)
  exact k.mono fun _ hy z => hy z (mem_univ _)

theorem smoothP : ContDiff ℝ ∞ pφ := by unfold pφ;fun_prop
theorem smoothScalar : ContDiff ℝ ∞ scalarGrad := by unfold scalarGrad;fun_prop

include a in
theorem smoothNorm : ContDiffAt ℝ ∞ scalarNorm p := by
  have g (j : Fin 3) := (contDiff_pi.mp smoothScalar j).contDiffAt (x := p)
  unfold scalarNorm
  simp only [Matrix.mulVec,dotProduct]
  exact ContDiffAt.sum fun i _ => (g i).mul (ContDiffAt.sum fun j _ =>
    ((GraphLog.entry i j).contDiff.contDiffAt.comp p (inverse a)).mul (g j))

include nz m

theorem smoothEnergy : ContDiffAt ℝ ∞ (energy B) y := by
  have u := (slot none).contDiffAt (x := y)
  have q := smoothMixed m nz
  have k : ContDiffAt ℝ ∞ (kinetic B) (y none) :=
    ((trace.contDiffAt.comp _ (q.mul q)).div_const B).sub
      (((trace.contDiffAt.comp _ q).pow 2).div_const (2*B))
  have v := (smoothRadius m).comp y u
  have b : ContDiffAt ℝ ∞ (fun _ => B) y := contDiffAt_const
  have w : ContDiffAt ℝ ∞ (fun _ => (2:ℝ)) y := contDiffAt_const
  have e : (2:ℝ) * radius (y none) ≠ 0 := mul_ne_zero (by norm_num) (positive m).ne'
  exact ((v.mul ((k.comp y u).sub (b.mul (smoothRicci m)))).add
    (((smoothP.contDiffAt.comp y u).pow 2).div (w.mul v) e)).add
    ((v.div_const 2).mul ((smoothNorm m).comp y u))

theorem smoothCov (i : Fin 3) : ContDiffAt ℝ ∞ (cov B i) y := by
  have u := (slot none).contDiffAt (x := y)
  have q := smoothMixed m nz
  have p := q.comp y u
  have c := (smoothConnection m i).comp y u
  have d := ((q.fderiv_right (m := ∞) (by simp)).comp y u).clm_apply
    (slot (some i)).contDiffAt
  exact (d.add (c.mul p)).sub (p.mul c)

theorem smoothMomentum (j : Fin 3) : ContDiffAt ℝ ∞ (momentum B j) y := by
  have u := (slot none).contDiffAt (x := y)
  have g := (contDiff_pi.mp smoothScalar j).contDiffAt.comp y u
  have d : ContDiffAt ℝ ∞ (fun y => ∑ i, cov B i y i j) y :=
    ContDiffAt.sum fun i _ => (GraphLog.entry i j).contDiff.contDiffAt.comp y (smoothCov nz m i)
  exact ((contDiffAt_const.mul ((smoothRadius m).comp y u)).mul d).add
    ((smoothP.contDiffAt.comp y u).mul g)

theorem smoothConstraint (f : Vec) : ContDiffAt ℝ ∞ (constraint B f) y :=
  (contDiffAt_const.mul (smoothEnergy nz m)).add
    (ContDiffAt.sum fun i _ => contDiffAt_const.mul (smoothMomentum nz m i))

end Gravity.ClockLocal
