module
public import Gravity.ClockTestBall
public import Gravity.ClockFilteredSources

/-! The same cutoff smears all eight components. The nonlinear
change of variables acts on the filtered phase point. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open TorusModes TorusParseval ClockLocal
open TorusCoefficients (average order)
open TorusComposition (compose)
open TorusScheme (filtered)
open HarmonicJets (Index)
open ClockSlice (valid)
open ClockProbe (Channel)
open scoped Matrix.Norms.Operator
variable {s : ℕ} (h : 6 ≤ s) {B : ℝ}

def density (B : ℝ) (b : Bool) (i : Index) (x : Phase) : C(Torus, ℝ) :=
  if b then compose (clock B (ClockLocal.unit i)) (site h x)
  else compose (constraint B (ClockLocal.unit i)) (jet h x)

theorem densitySmooth (nz : B ≠ 0) {x : Phase} (a : valid (order h) x) (b : Bool) (i : Index) :
    ContDiffAt ℝ ∞ (density h B b i) x := by
  cases b
  · exact (TorusComposition.smooth (smoothDensity h nz a (0,i))).comp x
      (jet h).contDiff.contDiffAt
  have c (z : Torus) : ContDiffAt ℝ ∞ (clock B (ClockLocal.unit i)) (site h x z) := by
    obtain ⟨_,_,l⟩ := splitAt h a z
    exact smoothClock l _ _
  exact (TorusComposition.smooth c).comp x (site h).contDiff.contDiffAt

def smear (B : ℝ) (b : Bool) : Tests →ₗ[ℝ] (Phase → ℝ) where
  toFun u x := ∑ i, average (u (b,i) * density h B b i x)
  map_add' u v := by ext x; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c u := by ext x; simp [Finset.mul_sum]

def filteredTest (B : ℝ) (m : ℕ) (b : Bool) : Tests →ₗ[ℝ] (Modes m → ℝ) where
  toFun u := cutoff h m (smear h B b u)
  map_add' u v := by ext x; simp [cutoff,mul_add]
  map_smul' c u := by ext x; simp [cutoff,mul_left_comm]

theorem smearSmooth (nz : B ≠ 0) (b : Bool) {x : Tests × Phase} (a : valid (order h) x.2) :
    ContDiffAt ℝ ∞ (fun y : Tests × Phase => smear h B b y.1 y.2) x := by
  refine ContDiffAt.sum (s := Finset.univ) (f := fun i (y : Tests × Phase) =>
    average (y.1 (b,i) * density h B b i y.2)) ?_
  intro i _
  have u : ContDiff ℝ ∞ (fun y : Tests × Phase => y.1 (b,i)) :=
    (ContinuousLinearMap.proj (b,i) : Tests →L[ℝ] C(Torus,ℝ)).contDiff.comp contDiff_fst
  have l := (densitySmooth h nz a b i).comp x (contDiff_snd.contDiffAt (n := ∞))
  exact average.contDiff.contDiffAt.comp x (u.contDiffAt.mul l)

theorem jointSmooth (nz : B ≠ 0) (m : ℕ) (b : Bool) :
    ContDiff ℝ ∞ (fun u : Tests × Modes m => filteredTest h B m b u.1 u.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases e : valid (order h) (filtered s m x.2)
  · have F : ContDiff ℝ ∞ (fun y : Tests × Modes m => (y.1,filtered s m y.2)) :=
      contDiff_fst.prodMk ((filtered s m).contDiff.comp contDiff_snd)
    have l := (smearSmooth h nz b (x := (x.1,filtered s m x.2)) e).comp x F.contDiffAt
    exact ((guard h m).choose_spec.1.comp contDiff_snd).contDiffAt.mul l
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    ((guard h m).choose_spec.2.2 x.2 e)] with y hy
  simp [filteredTest,cutoff,hy]

theorem onDirection (B : ℝ) (b : Bool) (i : Channel) :
    smear h B b (direction i) =
      if b then clockTest h B i else constraintTest h B i := by
  rcases i with ⟨k,b',j⟩
  ext x
  cases b <;> cases b' <;>
    simp [smear,direction,Pi.single_apply,ite_mul,density,clockTest,constraintTest,C,G,
      constraintMap,clockMap,apply_ite average]

end Gravity.ClockBall
