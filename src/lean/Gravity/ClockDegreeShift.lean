module
public import Gravity.ClockDegreeKernel

/-! A spatial shift enters through the symmetric covariant derivative
of the shift covector and its contraction with the raised scalar gradient.
No normality assumption is made on the connection. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Jet (Triple)
variable {N M : Patch → ℝ}

structure Geometry where
  Γ : Patch → Triple
  u : Patch → I → ℝ
  regular : ContDiff ℝ ∞ Γ
  smooth : ContDiff ℝ ∞ u

namespace Geometry
variable (g : Geometry)

def cov (W : I → Patch → ℝ) (x : Patch) (i j : I) :=
  partialD j (W i) x - ∑ k, g.Γ x k i j * W k x

def encode (C : Matrix3) (s : ℝ) : X :=
  ![C 0 0,C 1 1,C 2 2,(C 0 1 + C 1 0)/2,(C 0 2 + C 2 0)/2,(C 1 2 + C 2 1)/2,s]

def shift (N M : Patch → ℝ) (x : Patch) :=
  encode (g.cov (Y N M) x) (∑ i, g.u x i * Y N M i x)

theorem smoothY (n : Jet.smooth N) (m : Jet.smooth M) (i : I) : Jet.smooth (Y N M i) :=
  (n.mul (Jet.pd m i)).sub (m.mul (Jet.pd n i))

theorem smoothShift (n : Jet.smooth N) (m : Jet.smooth M) : ContDiff ℝ ∞ (g.shift N M) := by
  have c (i j : I) : ContDiff ℝ ∞ (fun x => g.cov (Y N M) x i j) := by
    refine (Jet.pd (smoothY n m i) j).sub (ContDiff.sum fun k _ => ?_)
    exact (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp g.regular k) i) j).mul (smoothY n m k)
  have s : ContDiff ℝ ∞ (fun x => ∑ i, g.u x i * Y N M i x) :=
    ContDiff.sum fun i _ => (contDiff_pi.mp g.smooth i).mul (smoothY n m i)
  apply contDiff_pi.mpr
  intro k
  fin_cases k <;> simp [shift,encode] <;> first
    | exact s
    | exact c _ _
    | exact ((c _ _).add (c _ _)).div_const _

theorem compactShift (n : HasCompactSupport N) (M : Patch → ℝ) :
    HasCompactSupport (g.shift N M) := by
  apply HasCompactSupport.intro (show IsCompact (tsupport N) from n)
  intro x hx
  have a : N =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have e (i : I) : Y N M i =ᶠ[𝓝 x] 0 := by
    filter_upwards [a,a.fderiv (𝕜 := ℝ)] with y hy d
    simp [Y,lapsePair,hy,d]
  have c (i j : I) : g.cov (Y N M) x i j = 0 := by
    simp [cov,partialD,(e i).fderiv_eq,fun k => (e k).eq_of_nhds]
  funext k
  fin_cases k <;> simp [shift,encode,c,fun i => (e i).eq_of_nhds]

end Geometry
end Gravity.ClockRecursion
