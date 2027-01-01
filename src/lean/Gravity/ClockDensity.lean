module
public import Gravity.ClockFrame
public import Mathlib.Analysis.Analytic.Uniqueness

/-! The implicit correction needs a nonzero derivative in a transverse
direction. Analyticity and the Hessian at zero remove that restriction. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

def weak (Ω : Set X) (f : X → ℝ) (b c e U : ℝ) :=
  ∀ p : Data, physical p.a p.Y 0 ∈ Ω →
    (∀ᶠ t in 𝓝 0, constraints f b c e U p.w p.a p.φ p.Y t) →
    ∃ V : Set Patch, ∃ op : IsOpen V, ∃ hv : 0 ∈ V, (p.chart op hv).closed f b c e

def available (w : I → ℝ) :=
  norm2 w ≠ 0 ∧ (∃ l, longitudinal w l) ∧ ∃ h, transverse w h ∧ h ≠ 0

theorem onPlane {Ω : Set X} {x S l h : X} {w : I → ℝ} {g b c e U : ℝ} {f : X → ℝ}
    (reg : AnalyticAt ℝ f x) (hx : x ∈ Ω) (used : b ≠ 0 ∨ e ≠ 0)
    (closed : weak Ω f b c e U) (n : norm2 w ≠ 0)
    (hl : longitudinal w l) (hh : transverse w h) (hs : compatible w x S g)
    (slope : fderiv ℝ f x h ≠ 0) (i : I) :
    response f b c e x (fun j => w j • S) (fun j => g * w j) i = 0 := by
  obtain ⟨a,φ,Y,aa,aφ,aY,a0,da,dφ,atx,dY,sol⟩ :=
    realize (c := c) (U := U) reg used n hl hh hs slope
  let p : Data := ⟨w,a,φ,Y,aa,aφ,aY,a0,da⟩
  obtain ⟨V,op,hv,eq⟩ := closed p (atx.symm ▸ hx) sol
  have center : (p.chart op hv).center = x := by
    simp [Chart.center,Data.chart,p,atx]
  have grad : (p.chart op hv).slope = (fun j => g*w j) := by
    simp [Chart.slope,Data.chart,p,a0,dφ]
  have jet : (p.chart op hv).jet = (fun j => w j • S) := by
    funext j
    simp [p.jet op hv,p,dY]
  rw [← center,← grad,← jet]
  exact Chart.read _ (by rw [center]; exact reg.contDiffAt) (p.regular op hv) eq i

theorem denseSlope {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {h : X} (ne : h ≠ 0) {x : X} (hx : x ∈ Ω) :
    ∃ᶠ z in 𝓝 x, fderiv ℝ f z h ≠ 0 := by
  by_contra! stop
  let F := fun z => fderiv ℝ f z h
  have an : AnalyticOnNhd ℝ F Ω := fun z hz =>
    ((ContinuousLinearMap.apply ℝ ℝ h).analyticAt _).fun_comp (reg z hz).fderiv
  have silent : EqOn F (fun _ => 0) Ω :=
    an.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) con hx stop
  have g : (fun z => fderiv ℝ f z h) =ᶠ[𝓝 (0:X)] fun _ => (0:ℝ) :=
    (show ∀ᶠ z in 𝓝 (0:X), z ∈ Ω from op.mem_nhds hz).mono fun z h => silent h
  have d := (reg _ hz).fderiv.differentiableAt
  have eq := g.fderiv_eq (𝕜 := ℝ)
  rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const h (0 : X))).fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : X)).fderiv] at eq
  apply ne
  apply nd
  rw [map_zero]
  ext v
  rw [((reg _ hz).contDiffAt (n := 2) |>.isSymmSndFDerivAt (by norm_num)).eq]
  simpa using congrArg (fun L : X →L[ℝ] ℝ => L v) eq

theorem rankOne {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (used : b ≠ 0 ∨ e ≠ 0) (closed : weak Ω f b c e U)
    {w : I → ℝ} (av : available w) {x : X} (hx : x ∈ Ω) {S : X} {g : ℝ}
    (hs : compatible w x S g) (i : I) :
    response f b c e x (fun j => w j • S) (fun j => g * w j) i = 0 := by
  obtain ⟨n,⟨l,hl⟩,h,hh,ne⟩ := av
  let Q := fun z : X => S + ((z 6 - x 6)*g/2) • l
  have comp (z : X) : compatible w z (Q z) g := by
    intro j
    unfold Q
    rw [contractAdd,hl.2.2,hs]
    ring
  let F := fun z => response f b c e z (fun j => w j • Q z) (fun j => g*w j) i
  have cf : ContinuousAt F x := by
    have r (j : I) := (regularR (reg x hx).contDiffAt b e i j).continuousAt_fderiv (by norm_num)
    have d := (reg x hx).fderiv.continuousAt
    unfold F response Q trK K V
    fun_prop
  have h0 : F x = 0 := by
    by_contra hn
    obtain ⟨z,hz',hzΩ,hne⟩ := ((denseSlope op con hz reg nd ne hx).and_eventually
      ((show ∀ᶠ z in 𝓝 x, z ∈ Ω from op.mem_nhds hx).and (cf.eventually_ne hn))).exists
    exact hne (onPlane (reg z hzΩ) hzΩ used closed n hl hh (comp z) hz' i)
  simpa [F,Q] using h0

end Plane
end Gravity.ClockKinetic
