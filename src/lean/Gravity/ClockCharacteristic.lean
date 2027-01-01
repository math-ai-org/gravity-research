module
public import Gravity.ClockMoving

/-! Differentiating the pulled gradient along the row characteristic gives
the linearized Hamiltonian equation, including for the commutator pulse. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}
open ClockQuadratureTime
variable {σ P : Type} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
  [TopologicalSpace P] (W : Device σ ι P)

theorem timeVelocity (p : P) (t : ℝ) (x : Space ι) :
    HasDerivAt (fun r => velocity c (W.F r p) x)
      (velocity c (timeSymbol W p t) x) t := by
  have e (i : ι) : HasDerivAt (fun r => velocity c (W.F r p) x i)
      (velocity c (timeSymbol W p t) x i) t := by
    have h : HasDerivAt (fun r => fderiv ℝ (W.F r p) x (dir c i x))
        (fderiv ℝ (timeSymbol W p t) x (dir c i x)) t := by
      simp only [differential]
      apply HasDerivAt.fun_sum
      exact fun j _ => (exchange (F := fun s => W.F s p) (timeContinuous W p)
        (timeDerivative W p) j t x).const_smul (dir c i x j)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have a : HasDerivAt (fun r i => velocity c (W.F r p) x i)
      (fun i => velocity c (timeSymbol W p t) x i) t := hasDerivAt_pi.mpr e
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t a

def gen := velocity (scaled W.n W.c) W.H

def variation (y : ℝ → Space ι) (p : P) (s r : ℝ) :=
  velocity (scaled W.n W.c) (W.F (s-r) p) (y r)

theorem linearized (y : ℝ → Space ι) (p : P) (s r : ℝ)
    (dy : HasDerivAt y (gen W (y r)) r)
    (h : Relations (scaled W.n W.c) (y r)) :
    HasDerivAt (variation W y p s)
      (fderiv ℝ (gen W) (y r) (variation W y p s r)) r := by
  let a := scaled W.n W.c
  let F := fun u t => velocity a (W.F (s-u) p) (y t)
  let G := fun u t => -velocity a (timeSymbol W p (s-u)) (y t)
  have dt (u t : ℝ) : HasDerivAt (fun v => F v t) (G u t) u := by
    simpa [F,G,Function.comp_def] using (timeVelocity (c := a) W p (s-u) (y t)).scomp
      (h := fun v => s-v) u ((hasDerivAt_id' u).const_sub s)
  have cont : ContinuousAt (Function.uncurry G) (r,r) :=
    (continuousVelocity (c := a) ((timeContinuous W p).comp
      (continuous_const.sub continuous_id)) dy.continuousAt).neg
  have ds : HasDerivAt (F r) (fderiv ℝ (velocity a (W.F (s-r) p)) (y r) (gen W (y r))) r :=
    ((ClockDecode.smooth _ _).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ dy
  have v := diagonal F G dt cont ds
  have id : G r r + fderiv ℝ (velocity a (W.F (s-r) p)) (y r) (gen W (y r)) =
      fderiv ℝ (gen W) (y r) (variation W y p s r) := by
    unfold G a timeSymbol gen variation
    rw [lie h _ _ W.realH]
    abel
  rw [id] at v
  exact v

theorem terminal (y : ℝ → Space ι) (p : P) (s : ℝ)
    (h : Relations (scaled W.n W.c) (y s)) :
    variation W y p s s =
      velocity (scaled W.n W.c) (W.C p) (y s) +
      (fderiv ℝ (gen W) (y s) (velocity (scaled W.n W.c) (W.G p) (y s)) -
        fderiv ℝ (velocity (scaled W.n W.c) (W.G p)) (y s) (gen W (y s))) := by
  have e : W.F 0 p = jointSymbol (scaled W.n W.c) W.H (W.C p) (W.G p) := by
    ext x
    rw [W.pull,W.start]
  rw [variation,sub_self,e,jointSymbol,gen,← lie h _ _ (W.realG p)]
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply,velo,dApply]
  rw [show ⇑(W.C p + principal (scaled W.n W.c) (W.G p) W.H) =
    W.C p + ⇑(principal (scaled W.n W.c) (W.G p) W.H) from rfl]
  rw [fderiv_add (SchwartzMap.differentiable _ _) (SchwartzMap.differentiable _ _)]
  rfl

end Gravity.ClockLie
