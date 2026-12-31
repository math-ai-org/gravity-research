module
public import Gravity.TorusRows

/-! Separate the undifferentiated field column from the derivative
blocks of the Lagrangian. All Sobolev and derivative corrections
are computed from the unweighted rows. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusConstitutive
open TorusModes TorusWave TorusGraph TorusPrincipal TorusWaveOrbit TorusOrbit
open TorusFlux TorusRows SpatialEnergy
open scoped ContDiff RealInnerProductSpace

structure Lower where
  speed : Op H
  flux : Axis → Op H
  source : Row

variable (B : Blocks) (L : Lower) (n : ℕ)

def velocity := speed B + L.speed.comp (slot (some none))
def current (i : Axis) := flux B i + (L.flux i).comp (slot (some none))

def data : TorusFlux.Data where
  velocity := weighted n (velocity B L)
  source := weighted n L.source
  flux i := weighted n (current B L i)
  dv i := TorusRows.derivative n i (velocity B L)
  df i := TorusRows.derivative n i (current B L i)

def pair {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : Axis) (v f : X →L[ℝ] H) := (inject (d i)).comp v - (inject none).comp f

theorem firstPair (P : TorusFlux.Data) (i : Axis) :
    first P i = pair i P.velocity (P.flux i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro a
  change first P i x a =
    (if a = d i then ContinuousLinearMap.id ℝ H else 0) (P.velocity x) -
    (if a = none then ContinuousLinearMap.id ℝ H else 0) (P.flux i x)
  rcases a with (_|_|j)
  · change -(P.flux i x) = _
    simp [d]
  · change (0:H) = _
    simp [d]
  · change (if j = i then P.velocity else 0) x = _
    by_cases e : j = i <;> simp [e,d]

def correction : Correction where
  smooth i := pair i (TorusRows.error n (velocity B L)) (TorusRows.error n (current B L i))
  field i := pair i L.speed (L.flux i)

theorem matchRows : Matches B (data B L n) (correction B L n) := by
  intro i x
  rw [firstPair,firstPair]
  let y := soften x
  let a := x (some none)
  change inject (d i) (weighted n (velocity B L) x) - inject none (weighted n (current B L i) x) =
    (inject (d i) (speed B x) - inject none (flux B i x)) +
      (inject (d i) (TorusRows.error n (velocity B L) y) -
        inject none (TorusRows.error n (current B L i) y) +
        (inject (d i) (L.speed a) - inject none (L.flux i a)))
  have v : velocity B L x = speed B x + L.speed a := rfl
  have f : current B L i x = flux B i x + L.flux i a := rfl
  rw [difference,difference,v,f]
  simp only [map_add,y]
  abel

variable {I : Set ℝ} {b : ℝ → Blocks} {l : ℝ → Lower}

structure Regular (I : Set ℝ) (b : ℝ → Blocks) (l : ℝ → Lower) : Prop where
  speed : Smooth I (fun t => velocity (b t) (l t)) ∞
  flux : ∀ i, Smooth I (fun t => current (b t) (l t) i) ∞
  source : Smooth I (fun t => (l t).source) ∞
  speedField : Smooth I (fun t => (l t).speed) ∞
  fluxField : ∀ i, Smooth I (fun t => (l t).flux i) ∞

theorem variation (h : Regular I b l) {t : ℝ} (ht : t ∈ I) (C : TorusLegendre.Coefficients)
    (y : Phase)
    (v : ∀ x, velocity (b t) (l t) (lowerAll (2*n) (lift x)) =
      lower (2*n) (TorusSymbol.change C y x))
    (f : ∀ x u, TorusSymbol.positionVariation (2*n) C y x u =
      ⟪(l t).source (lowerAll (2*n) (lift x)),lower (2*n) (lower 1 u)⟫ +
      ∑ i, ⟪current (b t) (l t) i (lowerAll (2*n) (lift x)),lower (2*n) (TorusGradient.gradient i u)⟫) :
    Variation (2*n) C (data (b t) (l t) n) y := by
  have inner (p q : H) : TorusModes.pair (2*n) p q = ⟪lower (2*n) p,lower (2*n) q⟫ := by
    change ⟪lower (2*(2*n)) p,q⟫ = _
    rw [two_mul,← TorusBessel.add,lp.inner_eq_tsum,lp.inner_eq_tsum]
    refine tsum_congr fun j => ?_
    simp only [lower,applyMul,Real.inner_apply]
    ring
  refine ⟨?_,?_,fun i => rule h.speed ht n i,fun i => rule (h.flux i) ht n i⟩
  · intro x
    apply TorusBessel.injective (2*n)
    exact (TorusRows.conjugation h.speed ht n _).trans (v x)
  · intro x u
    rw [f]
    simp only [data,inner,TorusRows.conjugation h.source ht]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TorusRows.conjugation (h.flux i) ht]


theorem smoothPair {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Moves X]
    (i : Axis) {v f : ℝ → X →L[ℝ] H} (hv : Smooth I v ∞) (hf : Smooth I f ∞) :
    Smooth I (fun t => pair i (v t) (f t)) ∞ :=
  ((inclusion (d i)).comp hv).sub ((inclusion none).comp hf)

theorem smoothLower (h : Regular I b l) :
    Smooth I (fun t => lowerOrder (data (b t) (l t) n)) ∞ := by
  unfold lowerOrder
  apply rows
  rintro (_|_|i)
  · exact (smoothWeighted h.source n).sub (smoothSum
      (fun i t => TorusRows.derivative n i (current (b t) (l t) i))
      fun i => smoothDerivative (h.flux i) n i)
  · exact smoothWeighted h.speed n
  · exact smoothDerivative h.speed n i

theorem smoothRemainder (h : Regular I b l) :
    Smooth I (fun t => remainder (data (b t) (l t) n) (correction (b t) (l t) n)) ∞ := by
  have grad (i : Axis) : Smooth I (fun _ => direction i) ∞ :=
    rows (fun _ a => (TorusGradient.gradient i).comp (slot a)) fun a =>
      (TorusJet.direction i).comp (proj a)
  have e (i : Axis) := (smoothPair i (smoothError h.speed n)
    (smoothError (h.flux i) n)).comp (grad i)
  have f (i : Axis) := (smoothPair i h.speedField (h.fluxField i)).comp (proj (d i))
  exact (smoothSum (fun i t => ((correction (b t) (l t) n).smooth i).comp (direction i) +
    ((correction (b t) (l t) n).field i).comp (slot (d i)))
    (fun i => (e i).add (f i))).add (smoothLower n h)

end Gravity.TorusConstitutive
