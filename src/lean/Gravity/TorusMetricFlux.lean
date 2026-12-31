module
public import Gravity.TorusCoordinateField

/-! The divergence of the variational flux includes the derivative
of the change of dependent variable, evaluated on the true field. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMetricFlux
open HarmonicJets (Index Two)
open TorusPartial TorusSpacetime TorusJetDensity TorusJetCoefficients TorusMetricVariation
open TorusCoordinateField TorusDensitized TorusLocal TorusPalatini
open TorusCoordinates (Mat)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def V (B : ℝ) (X : Field) (k i j : Index) (p : Event) := momentum B (J X p) k i j
def variation (B : ℝ) (X : Field) (p : Event) (k : Index) : Two :=
  fun i j => diff k (V B X k i j) p

theorem smoothFlux (B : ℝ) {x : Point} (d : good x) (k i j : Index) :
    ContDiffAt ℝ ∞ (fun y => momentum B y k i j) x := by
  have m (a b c : Index) : ContDiffAt ℝ ∞ (fun y => connection y a b c) x :=
    (entry b c).contDiff.contDiffAt.comp x (contDiffAt_pi.mp (TorusJetSmooth.christoffel d) a)
  have l : ContDiffAt ℝ ∞ (fun y => gauge y i) x :=
    contDiffAt_pi.mp (TorusJetSmooth.vector d) i
  unfold momentum flux
  by_cases e : k = j <;> simp only [e,ite_true,ite_false,Matrix.trace,Matrix.diag_apply] <;>
    fun_prop

theorem product {f : ℝ → Mat} {u : Mat} {A : ℝ → Two} {a : Two} {t : ℝ}
    (h : HasDerivAt f u t)
    (l : ∀ i j, HasDerivAt (fun r => A r i j) (a i j) t) :
    HasDerivAt (fun r => pairing (A r) (f r)) (pairing (A t) u + pairing a (f t)) t := by
  have m (i j : Index) : HasDerivAt (fun r => f r i j) (u i j) t :=
    (entry i j).hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun r => pair (f r) (A r)) (pair u (A t) + pair (f t) a) t
  simp only [pair,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (m i j).fun_mul (l i j)

variable {I : Set ℝ} {X : Field} {p : Event} (B : ℝ)

theorem alongFlux (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (U : Mat) (k : Index) :
    HasDerivAt (fun r => pairing (momentum B (J X (line p k r)) k) (direction X U (line p k r)))
      (pairing (momentum B (J X p) k) (DD (J X p) (tangent (J X p) k) U) +
        pairing (variation B X p k) (D (J X p) U)) (atTime p k) := by
  have a (i j : Index) := along ((jetSmooth hi h t).comp (smoothFlux B d k i j)) k
  have e := product (A := fun r => momentum B (J X (line p k r)) k)
    (a := variation B X p k) (directionDiff h t d U k) a
  rw [initial] at e
  exact e


open TorusBlocks TorusFirstVariation
open TorusFrame (Components)
open TorusCurrent (slot)

def input (B : ℝ) (X : Field) (p : Event) (k : Index) (v : Components) (r : ℝ) :=
  localForm B X (line p k r).1 (line p k r).2 (put (slot k) v)

theorem localSum (eq : equation B X p.1) (v : Components) :
    (∑ k, deriv (input B X p k v) (atTime p k)) =
      localForm B X p.1 p.2 (put (some none) v) := by
  rw [Fin.sum_univ_succ]
  exact eq p.2 v

theorem fluxDiff (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (k : Index) {v : Components} (z : v 10 = 0) :
    deriv (input B X p k v) (atTime p k) =
      pairing (momentum B (J X p) k) (DD (J X p) (tangent (J X p) k) (unpack v)) +
        pairing (variation B X p k) (D (J X p) (unpack v)) := by
  apply HasDerivAt.deriv
  apply (alongFlux B hi h t d (unpack v) k).congr_of_eventuallyEq
  have a := (along (jetSmooth hi h t) k).continuousAt
  have b : Filter.Tendsto (fun r => J X (line p k r)) (𝓝 (atTime p k)) (𝓝 (J X p)) := by
    simpa only [initial] using a.tendsto
  filter_upwards [b.eventually (openGood d)] with r hr
  exact differentiated hr B z k

theorem cancel (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (eq : equation B X p.1) {v : Components} (z : v 10 = 0) :
    (∑ k, pairing (variation B X p k) (D (J X p) (unpack v))) =
      pairing (position B (J X p)) (D (J X p) (unpack v)) := by
  have m := localSum B (p := p) eq v
  have e : localForm B X p.1 p.2 (put (some none) v) =
      pairing (position B (J X p)) (D (J X p) (unpack v)) +
        ∑ i, pairing (momentum B (J X p) i) (DD (J X p) (tangent (J X p) i) (unpack v)) :=
    undifferentiated d B z
  simp only [fluxDiff B hi h t d _ z,Finset.sum_add_distrib,e] at m
  rwa [add_comm,add_right_cancel_iff] at m

theorem arbitrary (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (eq : equation B X p.1) {U : Mat} (s : TorusPivot.Symmetric U) :
    (∑ k, pair U (variation B X p k)) = pair U (position B (J X p)) := by
  obtain ⟨W,ws,m⟩ := TorusConnection.lift (regular d)
    (TorusTetrad.symmetry (J X p (some none))) s
  let v := TorusCoordinates.pack (TorusCoordinates.entries W,0)
  have r : TorusCoordinates.raw v = (TorusCoordinates.entries W,0) :=
    TorusCoordinates.right ws
  have z : v 10 = 0 := congrArg Prod.snd r
  have u : unpack v = W := congrArg (fun y : HarmonicDensity.Value => Matrix.of y.1) r
  have b : D (J X p) (unpack v) = U := by rw [u]; exact m
  have e := cancel B hi h t d eq z
  rw [b] at e
  exact e

def test (i j : Index) : Mat := Matrix.of (fun a b =>
  (if i = a ∧ j = b then (1:ℝ) else 0) + (if j = a ∧ i = b then 1 else 0))

theorem symmetric (i j : Index) : TorusPivot.Symmetric (test i j) := by
  intro a b
  simp only [test,Matrix.of_apply]
  rw [add_comm]
  congr 2 <;> exact propext and_comm

theorem read (i j : Index) (f : Two) : pair (test i j) f = f i j + f j i := by
  simp [pair,test,add_mul,Finset.sum_add_distrib,ite_and]

theorem entries (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (eq : equation B X p.1) (i j : Index) :
    (∑ k, variation B X p k i j) + (∑ k, variation B X p k j i) =
      position B (J X p) i j + position B (J X p) j i := by
  simpa only [read,Finset.sum_add_distrib] using arbitrary B hi h t d eq (symmetric i j)
end Gravity.TorusMetricFlux
