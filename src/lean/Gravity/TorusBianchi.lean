module
public import Gravity.TorusContraction

/-! Contracted Bianchi identity on the actual spacetime field,
in coordinates adapted to the densitized inverse. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusBianchi
open HarmonicJets (Index)
open TorusSpacetime TorusPartial TorusCoordinateField TorusJetDensity
open TorusCurvature TorusContraction TorusRicci Filter
open scoped Matrix.Norms.Operator
open scoped Matrix Topology

structure Region (I : Set ℝ) (X : Field) : Prop where
  hi : IsOpen I
  h : Smooth I X
  chart : ∀ p : Event, p.1 ∈ I → good (J X p)

theorem region {I : Set ℝ} {X : Field} {N β} (hi : IsOpen I) (h : Smooth I X)
    (a : TorusRecovery.SplitField I X N β) : Region I X :=
  ⟨hi,h,fun p hp => TorusADM.chart (a _ hp p.2)⟩

def A (X : Field) : Family := fun i p => Γ X p i
def curvature (X : Field) (p : Event) : Curvature := fun i j => R (A X) i j p
def change (X : Field) (p : Event) : Derivative := fun i j k => diff i (R (A X) j k) p
def ricComponent (X : Field) (i j : Index) (p : Event) := ricci X p i j

variable {X : Field} {I : Set ℝ} {p : Event} (s : Region I X) (t : p.1 ∈ I)

theorem torsion (X : Field) (p : Event) : TorusConnection.TorsionFree (Γ X p) :=
  TorusConnection.torsion _ (sym (J X p))

theorem anti (X : Field) (p : Event) : Anti (curvature X p) :=
  fun i j => congrFun (antisym (A X) i j) p

theorem symM (X : Field) (p : Event) : TorusPivot.Symmetric (M X p) :=
  TorusConnection.symH (TorusTetrad.symmetry _)

include s t

theorem nearby : ∀ᶠ q in 𝓝 p, q.1 ∈ I := continuousAt_fst (s.hi.mem_nhds t)

theorem smoothA (i : Index) : smooth (A X i) p :=
  (jetSmooth s.hi s.h t).comp (contDiffAt_pi.mp (TorusJetSmooth.christoffel (s.chart _ t)) i)

theorem smoothM : smooth (M X) p :=
  (jetSmooth s.hi s.h t).comp (TorusJetSmooth.metric (s.chart _ t))

theorem compatible : Compatible (G X) (A X) p := by
  intro i
  rw [metricDiff s.h t]
  exact TorusConnection.compatible (TorusDensitized.unit (regular (s.chart _ t)))
    (TorusTetrad.symmetry _) (sym (J X p)) i

theorem metricSkew (i j : Index) :
    G X p * R (A X) i j p + (R (A X) i j p)ᵀ * G X p = 0 :=
  skew (metricSmooth s.h t) (smoothA s t) ((nearby s t).mono (fun _ h => compatible s h)) i j

theorem curvatureSkew : Skew (M X p) (curvature X p) :=
  fun i j => densitySkew (regular (s.chart _ t)) (TorusTetrad.symmetry _) (metricSkew s t i j)

theorem covariantSkew (i : Index) :
    Skew (M X p) (covariant (Γ X p) (curvature X p) (change X p) i) := by
  intro j k
  apply densitySkew (regular (s.chart _ t)) (TorusTetrad.symmetry _)
  exact exteriorSkew (metricSmooth s.h t) (smoothA s t) (compatible s t) i j k
    ((nearby s t).mono (fun _ h => metricSkew s h j k))

theorem contraction (i j : Index) : ric (curvature X p) i j = ricci X p j i := by
  have l : (∑ a, diff a (A X i) p a j) = ∑ a, diff a (christoffel X a j i) p := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TorusRicci.torsion X a j i]
    exact (TorusMatrixRules.entry (smoothA s t i) a a j).symm
  have u : (∑ a, diff i (A X a) p a j) = diff i (trace X j) p := by
    have m (a : Index) : diff i (A X a) p a j = diff i (A X j) p a a := by
      rw [← TorusMatrixRules.entry (smoothA s t a),← TorusMatrixRules.entry (smoothA s t j)]
      exact congrArg (fun f => diff i f p) (TorusRicci.torsion X a a j)
    simp only [m]
    exact (TorusMatrixRules.trace (smoothA s t j) i).symm
  have b : (∑ a, (A X a p * A X i p) a j) =
      ∑ k, christoffel X k j i p * trace X k p := by
    simp only [Matrix.mul_apply,trace,Matrix.trace,Matrix.diag_apply,christoffel,A,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
      by rw [torsion X p a a k,torsion X p i k j,mul_comm]
  have c : (∑ a, (A X i p * A X a p) a j) = (Γ X p j * Γ X p i).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
      by rw [torsion X p a k j]
  simp only [ric,Matrix.of_apply,curvature,R,Matrix.sub_apply,Matrix.add_apply,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,l,u,b,c,ricci]


theorem ricciValue (i j : Index) : ric (curvature X p) i j = ricci X p i j :=
  (contraction s t i j).trans (symmetric s.hi s.h t (s.chart _ t) j i)

theorem ricciDerivative (r i j : Index) :
    ric (change X p r) i j = diff r (ricComponent X i j) p := by
  have e : ricComponent X i j =ᶠ[𝓝 p] fun q => ric (curvature X q) i j :=
    (nearby s t).mono (fun _ h => (ricciValue s h i j).symm)
  rw [TorusRules.congr e]
  have u (a : Index) := (smoothR (smoothA s t) a i).clm (TorusDensitized.entry a j)
  refine Eq.trans ?_ (TorusRules.diffSum u r).symm
  change (∑ a, diff r (R (A X) a i) p a j) = _
  exact Finset.sum_congr rfl fun a _ =>
    (TorusMatrixRules.entry (smoothR (smoothA s t) a i) r a j).symm

theorem identity (k : Index) :
    2 * ((∑ i, ∑ j, M X p i j * diff i (ricComponent X k j) p) -
      ∑ j, TorusConnection.contracted (M X p) (Γ X p) j * ricci X p k j) =
    ∑ i, ∑ j, M X p i j * diff k (ricComponent X i j) p := by
  have e := TorusContraction.cyclic (covariantSkew s t)
    (fun i j b => antiExterior (smoothA s t) i j b)
    (fun i j b => TorusCurvature.cyclic (smoothA s t) i j b) k
  have v : TorusPivot.Symmetric (ric (curvature X p)) := fun i j =>
    (ricciValue s t i j).trans (contraction s t j i).symm
  rw [leftCovariant (curvatureSkew s t) (torsion X p),
    rightCovariant (curvatureSkew s t) (anti X p) (symM X p) v,
    leftRicci (symM X p),rightRicci (symM X p)] at e
  simpa only [ricciDerivative s t,ricciValue s t] using e
end Gravity.TorusBianchi
