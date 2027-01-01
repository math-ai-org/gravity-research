module
public import Gravity.ClockMomentum

/-! Solving both constraints on a neighbourhood. All data are constructed
before testing the weak bracket. No field equation for f is used. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

theorem physicalD {a : ℝ → ℝ} (a0 : a 0 = 0) (da : HasDerivAt a 0 0)
    {p : ℝ → X} {S : X} (dp : HasDerivAt p S 0) : HasDerivAt (physical a p) S 0 := by
  simpa only [a0,mul_zero, Real.exp_zero,one_smul,zero_smul, add_zero, one_mul] using! ((da.const_mul (-3)).exp.fun_smul dp)

theorem correct {x S h : X} {f : X → ℝ} (reg : AnalyticAt ℝ f x)
    (slope : fderiv ℝ f x h ≠ 0) {a : ℝ → ℝ}
    (aa : AnalyticAt ℝ a 0) (a0 : a 0 = 0) (da : HasDerivAt a 0 0)
    {p : ℝ → X} (ap : AnalyticAt ℝ p 0) (p0 : p 0 = x) (dp : HasDerivAt p S 0)
    (U : ℝ) {v : ℝ → ℝ} (av : AnalyticAt ℝ v 0) (v0 : v 0 = -(f x + U))
    (dv : HasDerivAt v (-fderiv ℝ f x S) 0) :
    ∃ y : ℝ → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = 0 ∧ HasDerivAt y 0 0 ∧ ∀ᶠ t in 𝓝 0,
      f (physical a (fun u => p u + y u • h) t) + U + v t = 0 := by
  let m := fun z : ℝ × ℝ => Real.exp (-3*a z.1) • (p z.1 + z.2 • h)
  let F := fun z : ℝ × ℝ => f (m z) + U + v z.1
  have m0 : m 0 = x := by simp [m,a0,p0]
  have am : AnalyticAt ℝ m 0 := by
    have A : AnalyticAt ℝ (fun z : ℝ × ℝ => a z.1) 0 :=
      aa.fun_comp (f := Prod.fst) analyticAt_fst
    have P : AnalyticAt ℝ (fun z : ℝ × ℝ => p z.1) 0 :=
      ap.fun_comp (f := Prod.fst) analyticAt_fst
    exact (analyticAt_const.fun_mul A).rexp'.fun_smul
      (P.fun_add (analyticAt_snd.fun_smul analyticAt_const))
  have fm : AnalyticAt ℝ f (m 0) := m0.symm ▸ reg
  have AF : AnalyticAt ℝ F 0 := ((fm.fun_comp am).fun_add analyticAt_const).fun_add
    (av.fun_comp (f := Prod.fst) analyticAt_fst)
  have z : F 0 = 0 := by simp [F,m0,v0]
  have r := reg.differentiableAt.hasFDerivAt
  have first : HasDerivAt (fun t => F (t,0)) 0 0 := by
    have d : HasDerivAt (fun t => m (t,0)) S 0 := by
      simpa only [m,zero_smul,add_zero] using! physicalD a0 da dp
    rw [← m0] at r
    simpa [F, Function.comp_def, m0] using!
      (((r.comp_hasDerivAt (f := fun t => m (t,0)) 0 d).add_const U).fun_add dv)
  have second : HasDerivAt (fun t => F (0,t)) (fderiv ℝ f x h) 0 := by
    have d : HasDerivAt (fun t => m (0,t)) h 0 := by
      simpa [m,a0,p0] using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x
    rw [← m0] at r
    simpa [F,Function.comp_def,m0] using!
      (((r.comp_hasDerivAt (f := fun t => m (0,t)) 0 d).add_const U).add_const (v 0))
  exact solveAnalytic AF z first second slope

theorem realize {x S l h : X} {w : I → ℝ} {g b c e U : ℝ} {f : X → ℝ}
    (reg : AnalyticAt ℝ f x) (used : b ≠ 0 ∨ e ≠ 0) (n : norm2 w ≠ 0)
    (hl : longitudinal w l) (hh : transverse w h) (hs : compatible w x S g)
    (slope : fderiv ℝ f x h ≠ 0) :
    ∃ a φ : ℝ → ℝ, ∃ Y : ℝ → X,
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ φ 0 ∧ AnalyticAt ℝ Y 0 ∧
      a 0 = 0 ∧ deriv a 0 = 0 ∧ deriv φ 0 = g ∧
      physical a Y 0 = x ∧ deriv (physical a Y) 0 = S ∧
      ∀ᶠ t in 𝓝 0, constraints f b c e U w a φ Y t := by
  obtain ⟨A,B,C,D,v0,dv⟩ := potentialMatch used n c g (-(f x + U)) (-fderiv ℝ f x S)
  let a := cubic 0 A C
  let φ := cubic g B D
  have aa := cubicA 0 A C 0
  have a0 : a 0 = 0 := by simp [a,cubic]
  have da : HasDerivAt a 0 0 := by simpa [cubicD] using aa.differentiableAt.hasDerivAt
  have av : AnalyticAt ℝ (potential b c e (norm2 w) a φ) 0 := by
    unfold potential a φ
    simp only [cubicDD,cubicD]
    have t : AnalyticAt ℝ (fun t => Real.exp (-2*cubic 0 A C t)) 0 :=
      (analyticAt_const.fun_mul aa).rexp'
    fun_prop
  let p := base x S l g A B C D
  obtain ⟨p0,dp⟩ := basePoint x S l g A B C D
  obtain ⟨y,ay,y0,dy,energy⟩ := correct reg slope aa a0 da (baseA x S l g A B C D 0)
    p0 dp U av v0 dv
  let Y := fun t => p t + y t • h
  have dY : HasDerivAt Y S 0 := by simpa using dp.fun_add (dy.smul_const h)
  refine ⟨a,φ,Y,aa,cubicA _ _ _ _,(baseA ..).fun_add (ay.fun_smul analyticAt_const),
    a0,da.deriv,by simp [φ,cubicD],by simp [physical,a0,Y,p,y0,p0],(physicalD a0 da dY).deriv,?_⟩
  filter_upwards [energy,ay.eventually_analyticAt] with t ht hyt
  exact ⟨ht,momentum hl hh hs A B C D hyt.differentiableAt⟩

end Plane
end Gravity.ClockKinetic
