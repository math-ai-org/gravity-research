module
public import Gravity.TorusJetCoefficients
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Differentiate the original density in every metric slot.
The Hessian of the coordinate change will cancel in the
Euler–Lagrange equation by symmetry of the second differential. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMetricVariation
open HarmonicJets (Index)
open TorusCoordinates (Mat)
open TorusDensitized TorusJetDensity TorusJetCoefficients TorusLocal TorusBlocks
open TorusTetrad
open TorusCurrent (slot gradient)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def delta (u : Point) := unpack (u (some none))
def D (x : Point) (U : Mat) := fderiv ℝ H (base x) U
def DD (x : Point) (U V : Mat) := fderiv ℝ (fderiv ℝ H) (base x) U V

theorem swap {x : Point} (d : good x) (U V : Mat) : DD x U V = DD x V U :=
  (smooth (regular d)).isSymmSndFDerivAt (by simp) U V

theorem line (x u : Point) : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x

theorem metricLine (x u : Point) :
    HasDerivAt (fun r : ℝ => base (x + r • u)) (delta u) 0 := by
  have e (r : ℝ) : base (x + r • u) = base x + r • delta u := by
    change TorusBasis.flat + unpack (x (some none) + r • u (some none)) =
      (TorusBasis.flat + unpack (x (some none))) + r • unpack (u (some none))
    rw [map_add,map_smul,add_assoc]
  simp only [e]
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (delta u)).const_add (base x)

theorem tangentLine (x u : Point) (i : Index) :
    HasDerivAt (fun r : ℝ => tangent (x + r • u) i) (tangent u i) 0 := by
  simp only [tangent,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (tangent u i)).const_add
    (tangent x i)

variable {x : Point} (d : good x) (u : Point)
include d

theorem densityLine :
    HasDerivAt (fun r : ℝ => metricDensity (x + r • u)) (D x (delta u)) 0 :=
  ((smooth (regular d)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (metricLine x u) (by simp)

theorem rateLine (i : Index) :
    HasDerivAt (fun r : ℝ => rate (x + r • u) i)
      (DD x (delta u) (tangent x i) + D x (tangent u i)) 0 := by
  have a := (((smooth (regular d)).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (metricLine x u) (by simp)
  have m := a.clm_apply (tangentLine x u i)
  simp only [Function.comp_apply,zero_smul,add_zero] at m
  exact m

theorem derivative (B : ℝ) (v : ∀ i, gradient u i = 0) :
    fderiv ℝ (integrand B localFrame) x u =
    pairing (position B x) (D x (delta u)) +
      ∑ i, pairing (momentum B x i) (DD x (delta u) (tangent x i) + D x (tangent u i)) := by
  have a := (TorusSmoothDensity.density (x := x) B (TorusTetrad.regular d).2).differentiableAt
    (by simp)
  have h := a.hasFDerivAt.fun_sub (TorusEnvelope.remainder B d).2
  rw [sub_zero] at h
  have b := h.comp_hasDerivAt_of_eq 0 (line x u) (by simp)
  apply b.unique
  have m := (pairing (position B x)).hasFDerivAt.comp_hasDerivAt 0 (densityLine d u)
  have p (i : Index) := (pairing (momentum B x i)).hasFDerivAt.comp_hasDerivAt 0 (rateLine d u i)
  apply (m.fun_add (HasDerivAt.fun_sum (fun i _ => p i))).congr_of_eventuallyEq
  have g (r : ℝ) : gradient (x + r • u) = gradient x := by
    funext i
    change gradient x i + r * gradient u i = _
    rw [v,mul_zero,add_zero]
  have l : Filter.Tendsto (fun r : ℝ => x + r • u) (𝓝 0) (𝓝 x) := by
    simpa using (line x u).continuousAt.tendsto
  filter_upwards [l.eventually (openGood d)] with r hr
  simp only [Function.comp_apply]
  rw [TorusJetDensity.split (D := connection x) B hr (TorusConnection.torsion (base x) (sym x)) (gauge x),
    add_sub_cancel_right,TorusJetCoefficients.value,g]
  rfl


omit d in
theorem other (i : Index) : slot i ≠ some none := by
  cases i using Fin.cases <;> simp [slot,TorusCurrent.column,TorusPointHessian.index,TorusWave.d]

omit d in
theorem injective : Function.Injective slot := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [slot,TorusCurrent.column,TorusPointHessian.index,TorusWave.d]

open TorusFrame (Components)
open TorusGraph (Slot)

omit d in
theorem test {v : Components} (h : v 10 = 0) (a : Slot) (i : Index) :
    gradient (put a v) i = 0 := by
  change (Pi.single a v : Point) (slot i) 10 = 0
  by_cases e : slot i = a <;> simp [e,h]

theorem undifferentiated (B : ℝ) {v : Components} (h : v 10 = 0) :
    fderiv ℝ (integrand B localFrame) x (put (some none) v) =
      pairing (position B x) (D x (unpack v)) +
        ∑ i, pairing (momentum B x i) (DD x (tangent x i) (unpack v)) := by
  have e : delta (put (some none) v) = unpack v := by
    change unpack ((Pi.single (some none) v : Point) (some none)) = _
    rw [Pi.single_eq_same]
  have f (i : Index) : tangent (put (some none) v) i = 0 := by
    change unpack ((Pi.single (some none) v : Point) (slot i)) = _
    rw [Pi.single_eq_of_ne (other i),map_zero]
  rw [derivative d _ B (test h _),e]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [f,show D x 0 = 0 from map_zero _,add_zero,swap d]

theorem differentiated (B : ℝ) {v : Components} (h : v 10 = 0) (k : Index) :
    fderiv ℝ (integrand B localFrame) x (put (slot k) v) =
      pairing (momentum B x k) (D x (unpack v)) := by
  have e : delta (put (slot k) v) = 0 := by
    change unpack ((Pi.single (slot k) v : Point) (some none)) = _
    rw [Pi.single_eq_of_ne (Ne.symm (other k)),map_zero]
  have f (i : Index) : tangent (put (slot k) v) i = if i = k then unpack v else 0 := by
    change unpack ((Pi.single (slot k) v : Point) (slot i)) = _
    by_cases a : i = k
    · subst i; simp
    · rw [Pi.single_eq_of_ne (mt (@injective i k) a),map_zero,ite_eq_right a]
  have y (i : Index) : DD x 0 (tangent x i) = 0 := by simp [DD]
  rw [derivative d _ B (test h _),e]
  simp only [D,map_zero,zero_add,y]
  rw [Finset.sum_eq_single k]
  · rw [f,ite_eq_left rfl]
  · intro i _ ne
    rw [f,ite_eq_right ne,map_zero,map_zero]
  · simp
end Gravity.TorusMetricVariation
