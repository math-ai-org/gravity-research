module
public import Gravity.ClockCurvedClosure

/-! The normal-coordinate construction is nonempty. For existence we
use one representative of each scalar curvature and scalar Laplacian.
Independence of the representative holds for all smooth extensions. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Jet

def sampleSecond (r d : ℝ) : Second :=
  (fun l i a j => if l = 1 ∧ i = 1 ∧ a = 0 ∧ j = 0 then -r/2 else 0,
   fun i j => if i = 0 ∧ j = 0 then d else 0)

def data (u : I → ℝ) (s : Second) : Background where
  A _ := unitMetric
  w _ := ((0,u),s)
  r _ := 1
  metric := contDiff_const
  fields := contDiff_const
  volume := contDiff_const
  unit := rfl
  one := rfl
  parallel := hasFDerivAt_const _ _
  stationary := hasFDerivAt_const _ _
  normal := rfl

def localValue (u : I → ℝ) (s : Second) (z : ℝ) : (data u s).Fiber where
  atValue _ := (1,z,unitMetric)
  regular _ := contDiffAt_const
  radius _ := rfl
  inverse _ := rfl

theorem sample (b c e r d : ℝ) (u : I → ℝ) :
    potential b c e unitMetric ((0,u),sampleSecond r d) =
      -b*r - e*d - c*(∑ i, u i ^ 2) := by
  have h (i j : I) : christ unitMetric 0 i j = 0 := by
    funext k
    simp [christ,lower]
  have id (F : I → I → ℝ) : (∑ i, ∑ j, unitMetric i j * F i j) = ∑ i, F i i := by
    simp [unitMetric,ite_mul]
  have z (l a d : I) : inverseD unitMetric 0 l a d = 0 := by simp [inverseD]
  rw [potential,id]
  simp only [curv,christD,h,z,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,add_zero]
  norm_num [christ,lower,Fin.sum_univ_three,sampleSecond,unitMetric]
  ring

end Jet

namespace Chart
variable (q : Chart) (f : X → ℝ) (b c e : ℝ)

def extension (φ : Patch → ℝ) (U : ℝ) : q.Frames where
  p x := Jet.data (q.grad x) (Jet.sampleSecond (q.scalar x) (q.laplacian φ x))
  a x := Jet.localValue _ _ (f (q.mom x) + U)
  grad _ := rfl

theorem realizeDensity (φ : Patch → ℝ) (U : ℝ) :
    ∃ r : q.Frames, ∀ x, Jet.Background.integrand b c e (r.a x) 0 0 =
      f (q.mom x) - b*q.scalar x - e*q.laplacian φ x - c*(∑ i, q.grad x i ^ 2) + U := by
  refine ⟨q.extension f φ U,fun x => ?_⟩
  simp [extension,Jet.Background.integrand,Jet.localValue,Jet.data,Jet.sample]
  ring

theorem independent (r t : q.Frames) (N M : Patch → ℝ) :
    q.functionalPair f b c e r N M = q.functionalPair f b c e t N M := by
  rw [q.functionalEq,q.functionalEq,q.canonicalEq,q.canonicalEq]

end Chart
end Gravity.ClockKinetic
