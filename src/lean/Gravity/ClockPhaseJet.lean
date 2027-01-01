module
public import Gravity.ClockProbeVariation

/-! Two spatial derivatives of the configuration and one of its
canonical momentum in continuous representatives. Construction
precedes both the cutoff and the change to ADM variables. -/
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

def pack {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι → Phase →L[ℝ] C(Torus,E)) : Phase →L[ℝ] C(Torus,ι → E) :=
  let L : Phase →ₗ[ℝ] C(Torus,ι → E) := {
    toFun := fun x => ⟨fun z a => A a x z,continuous_pi fun a => (A a x).continuous⟩
    map_add' := fun x y => ContinuousMap.ext fun z => funext fun i =>
      congrArg (fun f : C(Torus,E) => f z) (map_add (A i) x y)
    map_smul' := fun r x => ContinuousMap.ext fun z => funext fun i =>
      congrArg (fun f : C(Torus,E) => f z) (map_smul (A i) r x) }
  L.mkContinuous ‖A‖ fun x => by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact fun a => ((A a x).norm_coe_le_norm z).trans (((A a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm A a) (norm_nonneg _)))

def args := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap
def site := (sample (order h)).comp args

def derivative (i : Fin 3) : Phase →L[ℝ] C(Torus,Point) := pack fun a =>
  (realize (show 3 ≤ s-1 by omega)).comp ((gradient i).comp ((extract a).comp args))

abbrev Jet := Option (Fin 3) → Point

def jet : Phase →L[ℝ] C(Torus,Jet) :=
  pack fun i => i.elim (site h) (derivative h)

def line (z : Torus) (i : Fin 3) (r : ℝ) :=
  z + TorusShift.displacement (r • TorusGenerator.axis i)

theorem config (x : Phase) (z : Torus) (i : Fin 3) :
    HasDerivAt (fun r => site h x (line z i r) (some none)) (site h x z (some (some i))) 0 := by
  have d := (realize (order h)).hasFDerivAt.comp_hasDerivAt 0
    (TorusGenerator.derivative.mp (TorusBessel.derive i x.fst))
  have e := (ContinuousMap.evalCLM ℝ z : Fields →L[ℝ] Components).hasFDerivAt.comp_hasDerivAt 0 d
  apply e.congr_of_eventuallyEq
  filter_upwards with r
  exact (TorusProduct.shiftRealize (order h) _ _ z).symm

theorem lowers (p : H) :
    realize (order h) p = realize (show 3 ≤ s-1 by omega) (lower 1 p) := by
  apply TorusContinuous.unique
  filter_upwards [represents (order h) p,
    represents (show 3 ≤ s-1 by omega) (lower 1 p)] with z a b
  refine a.trans (Eq.trans ?_ b.symm)
  rw [TorusProduct.readLower,show s-1+1=s by omega]

theorem spatial (x : Phase) (z : Torus) (i : Fin 3) :
    HasDerivAt (fun r => site h x (line z i r)) (derivative h i x z) 0 := by
  apply hasDerivAt_pi.mpr
  intro a
  let p := extract a (args x)
  have d := (realize (show 3 ≤ s-1 by omega)).hasFDerivAt.comp_hasDerivAt 0
    (TorusGenerator.derivative.mp (TorusBessel.derive i p))
  have e := (ContinuousMap.evalCLM ℝ z : Fields →L[ℝ] Components).hasFDerivAt.comp_hasDerivAt 0 d
  apply e.congr_of_eventuallyEq
  filter_upwards with r
  change realize (order h) p (line z i r) = _
  rw [lowers h]
  exact (TorusProduct.shiftRealize _ _ _ z).symm

theorem chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Phase) (z : Torus)
    (i : Fin 3) {f : Point → E} (a : ContDiffAt ℝ ∞ f (site h x z)) :
    dx i (fun y => f (site h x y)) z =
      fderiv ℝ f (site h x z) (derivative h i x z) := by
  have e : line z i 0 = z := by simp [line,show TorusShift.displacement 0 = 0 from rfl]
  have b : ContDiffAt ℝ ∞ f (site h x (line z i 0)) := e.symm ▸ a
  have d := (b.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (spatial h x z i)
  exact d.deriv.trans (by rw [e])

end Gravity.ClockLocal
