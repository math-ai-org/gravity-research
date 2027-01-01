module
public import Gravity.TorusConstitutive

/-! Change of Sobolev order for the graph and its differentiated fluxes. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusGraph TorusEmbedding TorusTail TorusRows TorusWave
open TorusFlux TorusConstitutive TorusPrincipal TorusOrbit TorusLinear
open Set Filter Topology
open scoped ContDiff
variable {n p m : ℕ} {I : Set ℝ} {t : ℝ}

theorem lowerGraph (s : ℕ) (x : Phase) :
    lowerAll s (lift x) = lift (smoother s x) := by
  apply PiLp.ext
  intro a
  rcases a with (_|_|i)
  · rfl
  · change lower s (lower 1 x.fst) = lower 1 (lower s x.fst)
    rw [TorusBessel.add,TorusBessel.add,add_comm]
  · change lower s (TorusGradient.gradient i x.fst) = TorusGradient.gradient i (lower s x.fst)
    refine lp.ext (funext fun j => ?_)
    rw [lower,applyMul,TorusGradient.coeff,TorusGradient.coeff,applyMul,
      show TorusModes.factor s (TorusGradient.reverse j) = TorusModes.factor s j by
        simp [TorusModes.factor,weight,frequency,TorusGradient.reflect]]
    ring

theorem lowerMode (s m : ℕ) (x : Modes m) :
    lowerAll s (lift (embed s m x)) = lift (embed 0 m x) := by
  rw [lowerGraph]
  exact congrArg lift (by simpa only [zero_add] using TorusOrders.lowerEmbed 0 s m x)

theorem lowerSmooth (s m : ℕ) (x : G) :
    lowerAll s (TorusGraph.smooth m x) = TorusGraph.smooth m (lowerAll s x) := by
  apply PiLp.ext
  intro a
  change lower s (cut m (x a)) = cut m (lower s (x a))
  refine lp.ext (funext fun j => ?_)
  simp only [cut,lower,applyMul]
  ring

theorem lowerTest (s m : ℕ) (x : Modes m) :
    lowerAll s (lift (TorusScheme.filtered s m x)) = lift (TorusScheme.filtered 0 m x) := by
  change lowerAll s (lift (TorusModes.filter m (embed s m x))) =
    lift (TorusModes.filter m (embed 0 m x))
  rw [TorusGraph.commute,TorusGraph.commute,lowerSmooth,lowerMode]

theorem lowerInjective (s : ℕ) : Function.Injective (lowerAll s) := by
  intro x y h
  exact PiLp.ext fun a => TorusBessel.injective s (congrArg (fun v : G => v a) h)

theorem lowerD {i : Axis} {x y : H} (h : Derivative i x y) (s : ℕ) :
    Derivative i (lower s x) (lower s y) := by
  intro j
  rw [lower,applyMul,applyMul,h,
    show TorusModes.factor s (TorusGradient.reverse j) = TorusModes.factor s j by
      simp [TorusModes.factor,weight,frequency,TorusGradient.reflect]]
  ring

theorem rowD {A : ℝ → Row} (h : Smooth I A ∞) (ht : t ∈ I)
    {x y : Phase} {d e : Axis → G} (hd : Gradients x d) (he : Gradients y e)
    (eq : lowerAll (2*n) (lift x) = lowerAll (2*p) (lift y)) (i : Axis) :
    lower (2*n) (weighted n (A t) (d i) + TorusRows.derivative n i (A t) (lift x)) =
      lower (2*p) (weighted p (A t) (e i) + TorusRows.derivative p i (A t) (lift y)) := by
  refine lp.ext (funext fun j => ?_)
  rw [lowerD (rule h ht n i x d hd) (2*n) j,lowerD (rule h ht p i y e he) (2*p) j,
    conjugation h ht,conjugation h ht,eq]
def fluxGraph (P : TorusFlux.Data) (x : Phase) (d : Axis → G) :=
  (∑ i, TorusFlux.first P i (d i)) + lowerOrder P (lift x)

theorem changeGraph {B : ℝ → Blocks} {L : ℝ → Lower} (h : Regular I B L) (ht : t ∈ I)
    {x y : Phase} {d e : Axis → G} (hd : Gradients x d) (he : Gradients y e)
    (eq : lowerAll (2*n) (lift x) = lowerAll (2*p) (lift y)) :
    lowerAll (2*n) (fluxGraph (data (B t) (L t) n) x d) =
      lowerAll (2*p) (fluxGraph (data (B t) (L t) p) y e) := by
  apply PiLp.ext
  intro a
  change lower (2*n) (fluxGraph _ x d a) = lower (2*p) (fluxGraph _ y e a)
  unfold fluxGraph
  rcases a with (_|_|i)
  · rw [TorusFlux.force,TorusFlux.force,map_sub,map_sub,map_sum,map_sum]
    unfold data
    dsimp only
    rw [conjugation h.source ht,conjugation h.source ht,eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => rowD (h.flux j) ht hd he eq j
  · rw [TorusFlux.value,TorusFlux.value]
    exact (conjugation h.speed ht n _).trans ((congrArg _ eq).trans
      (conjugation h.speed ht p _).symm)
  · rw [TorusFlux.grad,TorusFlux.grad]
    exact rowD h.speed ht hd he eq i
end Gravity.ClockTangent
