module
public import Gravity.TorusMetricFlux

/-! Elementary calculus for scalar components of periodic tensors. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusRules
open TorusPartial Filter
open HarmonicJets (Index)
open scoped ContDiff Topology

variable {f g : Event → ℝ} {p : Event}

theorem constant (a : ℝ) : smooth (fun _ => a) p := contDiffAt_const

theorem add (h : smooth f p) (k : smooth g p) : smooth (fun x => f x + g x) p :=
  ContDiffAt.add h k

theorem sub (h : smooth f p) (k : smooth g p) : smooth (fun x => f x - g x) p :=
  ContDiffAt.sub h k

theorem mul (h : smooth f p) (k : smooth g p) : smooth (fun x => f x * g x) p :=
  ContDiffAt.mul h k

theorem sum {A : Index → Event → ℝ} (h : ∀ i, smooth (A i) p) :
    smooth (fun q => ∑ i, A i q) p := by
  change ContDiffAt ℝ ∞ (fun u => ∑ i, A i (shift p u)) (origin p)
  exact ContDiffAt.sum (fun i _ => h i)

theorem diffAdd (h : smooth f p) (k : smooth g p) (i : Index) :
    diff i (fun x => f x + g x) p = diff i f p + diff i g p :=
  (diffAlong (add h k) i).trans ((along h i).fun_add (along k i)).deriv

theorem diffSub (h : smooth f p) (k : smooth g p) (i : Index) :
    diff i (fun x => f x - g x) p = diff i f p - diff i g p :=
  (diffAlong (sub h k) i).trans ((along h i).fun_sub (along k i)).deriv

theorem diffMul (h : smooth f p) (k : smooth g p) (i : Index) :
    diff i (fun x => f x * g x) p = diff i f p * g p + f p * diff i g p := by
  have a := ((along h i).fun_mul (along k i)).deriv
  rw [initial] at a
  exact (diffAlong (mul h k) i).trans a

theorem diffSum {A : Index → Event → ℝ} (h : ∀ j, smooth (A j) p) (i : Index) :
    diff i (fun q => ∑ j, A j q) p = ∑ j, diff i (A j) p :=
  (diffAlong (sum h) i).trans (HasDerivAt.fun_sum fun j _ => along (h j) i).deriv

theorem coeff (h : smooth f p) (a : ℝ) (i : Index) :
    diff i (fun q => a * f q) p = a * diff i f p :=
  (diffAlong (mul (constant a) h) i).trans ((along h i).const_mul a).deriv

theorem neg (h : smooth f p) (i : Index) :
    diff i (fun q => -f q) p = -diff i f p := by
  simpa only [neg_one_mul] using coeff h (-1) i

theorem congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Event → E} (e : a =ᶠ[𝓝 p] b) (i : Index) : diff i a p = diff i b p := by
  have h : ContinuousAt (shift p) (origin p) := by unfold shift TorusShift.displacement; fun_prop
  have m : Tendsto (shift p) (𝓝 (origin p)) (𝓝 p) := by simpa only [center] using h.tendsto
  exact DFunLike.congr_fun ((e.comp_tendsto m).fderiv_eq (𝕜 := ℝ)) _

end Gravity.TorusRules
