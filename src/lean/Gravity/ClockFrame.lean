module
public import Gravity.ClockLocalFlux
public import Gravity.ClockSolutions

/-! Reading the conformal data in a normal frame. Only regularity at the
base point is needed to localize the bracket. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Chart
variable (q : Chart)

def smooth :=
  ContDiffAt ℝ 1 q.density q.origin ∧ (∀ i j, ContDiffAt ℝ 1 (q.frame i j) q.origin) ∧
  (∀ i j k, ContDiffAt ℝ 1 (q.gamma i j k) q.origin) ∧
  ContDiffAt ℝ 1 q.mom q.origin ∧ (∀ i, ContDiffAt ℝ 1 (fun y => q.grad y i) q.origin)

theorem read {f : X → ℝ} {b c e : ℝ} (reg : ContDiffAt ℝ 3 f q.center)
    (h : q.smooth) (weak : q.closed f b c e) (i : I) :
    response f b c e q.center q.jet q.slope i = 0 := by
  obtain ⟨hd,hf,hg,hm,hu⟩ := h
  have a (j k : I) : ContDiffAt ℝ 1 (q.flux f b e j k) q.origin := by
    unfold flux
    apply hd.mul
    apply ContDiffAt.sum
    intro l _
    apply ContDiffAt.sum
    intro m _
    exact ((hf j l).mul (hf k m)).mul
      (((regularR reg b e l m).of_le (by norm_num)).fun_comp q.origin hm)
  have d (j : I) : ContDiffAt ℝ 1 (q.drift f b c e j) q.origin := by
    have der := (reg.fderiv_right (m := 1) (by norm_num)).fun_comp q.origin hm
    have k (l m : I) : ContDiffAt ℝ 1 (fun y => K f l m (q.mom y)) q.origin :=
      (der.clm_apply contDiffAt_const).div_const _
    have v : ContDiffAt ℝ 1 (fun y => V f (q.mom y)) q.origin := der.clm_apply contDiffAt_const
    have t := ((k 0 0).add (k 1 1)).add (k 2 2)
    unfold drift
    apply ContDiffAt.add
    · exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ => (hg j l m).mul (a l m)
    apply hd.mul
    apply ContDiffAt.sum
    intro l _
    exact (hf j l).mul ((contDiffAt_const.mul ((t.mul (hu l)).sub (contDiffAt_const.mul
      (ContDiffAt.sum fun m _ => (k l m).mul (hu m))))).add
        ((contDiffAt_const.mul v).mul (hu l)))
  rw [← q.normalDivergence b c e reg]
  exact localParts a d (q.op.mem_nhds q.inside) weak i

end Chart

namespace Plane

def coord (w : I → ℝ) : Patch →L[ℝ] ℝ := ∑ i, w i • EuclideanSpace.proj i

theorem coordDir (w : I → ℝ) (i : I) : coord w (dir i) = w i := by
  simp [coord,dir,EuclideanSpace.single,PiLp.single_apply]

structure Data where
  w : I → ℝ
  a : ℝ → ℝ
  φ : ℝ → ℝ
  Y : ℝ → X
  aa : AnalyticAt ℝ a 0
  aφ : AnalyticAt ℝ φ 0
  aY : AnalyticAt ℝ Y 0
  a0 : a 0 = 0
  da : deriv a 0 = 0

namespace Data

variable (p : Data)

theorem momA : AnalyticAt ℝ (physical p.a p.Y) 0 :=
  (analyticAt_const.fun_mul p.aa).rexp'.fun_smul p.aY

theorem along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun z => f (coord p.w z)) 0 := by
  apply AnalyticAt.fun_comp _ ((coord p.w).analyticAt 0)
  rwa [map_zero]

theorem scaleD (r : ℝ) :
    HasFDerivAt (fun z => Real.exp (r*p.a (coord p.w z))) (0 : Patch →L[ℝ] ℝ) 0 := by
  have h : HasDerivAt (fun t => Real.exp (r*p.a t)) 0 (coord p.w 0) := by
    rw [map_zero]
    simpa [p.da] using (p.aa.differentiableAt.hasDerivAt.const_mul r).exp
  simpa [Function.comp_def] using h.comp_hasFDerivAt 0 (coord p.w).hasFDerivAt

def chart {U : Set Patch} (op : IsOpen U) (hu : 0 ∈ U) : Chart where
  patch := U
  op := op
  origin := 0
  inside := hu
  mom z := physical p.a p.Y (coord p.w z)
  grad z i := Real.exp (-1*p.a (coord p.w z)) * deriv p.φ (coord p.w z) * p.w i
  frame i j z := Real.exp (-1*p.a (coord p.w z)) * (if i = j then 1 else 0)
  density z := Real.exp (3*p.a (coord p.w z))
  gamma i j k z := deriv p.a (coord p.w z) *
    ((if i = j then p.w k else 0) + (if i = k then p.w j else 0) -
      (if j = k then p.w i else 0))
  normal i j := by simp [p.a0]
  parallel i j := by simpa using (p.scaleD (-1)).mul_const (if i = j then (1:ℝ) else 0)
  volume := by simp [p.a0]
  constant := p.scaleD 3
  flat i j k := by simp [p.da]
  diff := (p.along p.momA).differentiableAt

variable {U : Set Patch} (op : IsOpen U) (hu : 0 ∈ U)

theorem regular : (p.chart op hu).smooth := by
  have E (r : ℝ) : ContDiffAt ℝ 1 (fun z => Real.exp (r*p.a (coord p.w z))) 0 :=
    (analyticAt_const.fun_mul (p.along p.aa)).rexp'.contDiffAt
  exact ⟨E 3, fun _ _ => (E (-1)).mul contDiffAt_const,
    fun _ _ _ => (p.along p.aa.deriv).contDiffAt.mul contDiffAt_const,
    (p.along p.momA).contDiffAt, fun _ => ((E (-1)).mul
      (p.along p.aφ.deriv).contDiffAt).mul contDiffAt_const⟩

theorem jet (j : I) :
    (p.chart op hu).jet j = p.w j • deriv (physical p.a p.Y) 0 := by
  have d : HasDerivAt (physical p.a p.Y) (deriv (physical p.a p.Y) 0) (coord p.w 0) := by
    rw [map_zero]
    exact p.momA.differentiableAt.hasDerivAt
  change fderiv ℝ (physical p.a p.Y ∘ coord p.w) 0 (dir j) = _
  rw [(d.hasFDerivAt.comp 0 (coord p.w).hasFDerivAt).fderiv]
  simp [coordDir]

end Data
end Plane
end Gravity.ClockKinetic
