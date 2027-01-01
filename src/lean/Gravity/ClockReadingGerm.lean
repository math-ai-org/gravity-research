module
public import Gravity.ClockReadingAdd
public import Gravity.ClockPotentialProlongation

/-! Localization of the second lapse. A finite spatial jet depends
only on the germ of a smooth function. Check this for the metric and
scalar jets through order two, including mixed derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Reading
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O U V : Set Patch}
  {N M L : Patch → ℝ} {P : Patch → X} {x : Patch}
open Potential (derivatives prolong field D D_eq regularD)

def LocalJet (J : Prolongation B) :=
  ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ y, f =ᶠ[𝓝 y] g → J.op f y = J.op g y

theorem nearD (n : smooth N) (m : smooth M) (a : N =ᶠ[𝓝 x] M) (i : I) :
    D i N =ᶠ[𝓝 x] D i M := by
  rw [D_eq i n,D_eq i m]
  filter_upwards [a.fderiv (𝕜 := ℝ)] with y e
  rw [partialD,partialD,e]

theorem localProlong : LocalJet prolong := by
  intro f g a b y e
  have p (i) : smooth (field i f) := contDiff_pi.mp a i
  have q (i) : smooth (field i g) := contDiff_pi.mp b i
  have h (i) : field i f =ᶠ[𝓝 y] field i g :=
    e.mono fun _ r => congrFun r _
  have k (i j) := nearD (p i) (q i) (h i) j
  have r (i j l) := nearD (regularD j (p i)) (regularD j (q i)) (k i j) l
  change derivatives f y = derivatives g y
  exact Prod.ext e.eq_of_nhds (Prod.ext
    (Prod.ext (funext fun i => funext fun j => funext fun l => (k (slot j l) i).eq_of_nhds)
      (funext fun i => (k 6 i).eq_of_nhds))
    (Prod.ext (funext fun i => funext fun j => funext fun l => funext fun t =>
      (r (slot l t) j i).eq_of_nhds)
      (funext fun i => funext fun j => (r 6 j i).eq_of_nhds)))

theorem shiftCongr (g : Geometry) (e : M =ᶠ[𝓝 x] L ∨ N =ᶠ[𝓝 x] 0) :
    g.shift N M x = g.shift N L x := by
  have a (i) : Y N M i =ᶠ[𝓝 x] Y N L i := by
    rcases e with e|e
    · filter_upwards [e,e.fderiv (𝕜 := ℝ)] with y h d
      simp only [Y,lapsePair,h,d]
    filter_upwards [e,e.fderiv (𝕜 := ℝ)] with y h d
    simp [Y,lapsePair,h,d]
  have k (i j) : g.cov (Y N M) x i j = g.cov (Y N L) x i j := by
    simp only [Geometry.cov,partialD,(a i).fderiv_eq,fun k => (a k).eq_of_nhds]
  simp only [Geometry.shift,fun i => (a i).eq_of_nhds,show g.cov (Y N M) x =
    g.cov (Y N L) x from funext fun i => funext fun j => k i j]

theorem exchangeCongr (j : LocalJet J) {v : Patch → X}
    (n : ContDiff ℝ ∞ (N • v)) (m : ContDiff ℝ ∞ (M • v)) (l : ContDiff ℝ ∞ (L • v))
    (e : M =ᶠ[𝓝 x] L ∨ N =ᶠ[𝓝 x] 0) :
    J.exchange N M v x = J.exchange N L v x := by
  simp only [Prolongation.exchange,Pi.sub_apply,Pi.smul_apply']
  rcases e with h|h
  · rw [h.eq_of_nhds,j _ _ m l x (h.mono fun y hy => congrArg (· • v y) hy)]
  have r : N • v =ᶠ[𝓝 x] 0 := by
    filter_upwards [h] with y hy
    simp [Pi.smul_apply',hy]
  rw [j _ 0 n contDiff_const x r, map_zero,h.eq_of_nhds]
  simp

end Gravity.ClockRecursion.Reading
