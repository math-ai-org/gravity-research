module
public import Gravity.TorusBianchi

/-! Densitized divergence and the scalar equation in the same
coordinates as the contracted Bianchi identity. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusBalance
open HarmonicJets (Index)
open TorusSpacetime TorusPartial TorusCoordinateField TorusJetDensity
open TorusBianchi TorusRicci TorusRules Filter
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

abbrev Vector := Index → Event → ℝ
abbrev Tensor := Index → Vector

def m (X : Field) (i j : Index) (p : Event) := M X p i j
def dm (X : Field) (j : Index) (p : Event) := ∑ i, diff i (m X j i) p
def gradient (X : Field) (i : Index) (p : Event) := w X p i
def raise (X : Field) (u : Vector) (i : Index) (p : Event) := ∑ j, M X p i j * u j p
def divergence (X : Field) (u : Vector) (p : Event) := ∑ i, diff i (raise X u i) p
def balance (X : Field) (U : Tensor) (k : Index) (p : Event) :=
  2 * ((∑ i, ∑ j, M X p i j * diff i (U k j) p) + ∑ j, dm X j p * U k j p) -
    ∑ i, ∑ j, M X p i j * diff k (U i j) p

variable {X : Field} {I : Set ℝ} {p : Event} (s : Region I X) (t : p.1 ∈ I)

theorem exchange (X : Field) (p : Event) (f : Index → Index → ℝ) :
    (∑ i, ∑ j, M X p i j * f j i) = ∑ i, ∑ j, M X p i j * f i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symM X p j i]

include s t

theorem metric (i j : Index) : smooth (m X i j) p :=
  (smoothM s t).clm (TorusDensitized.entry i j)

theorem derivative (j : Index) :
    dm X j p = TorusConnection.div (rate (J X p)) j := by
  unfold dm TorusConnection.div
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← densityDiff s.h t (s.chart _ t)]
  exact TorusMatrixRules.entry (smoothM s t) i j i

theorem contracted (j : Index) :
    dm X j p = -TorusConnection.contracted (M X p) (Γ X p) j := by
  have e := TorusConnection.contractedDerivative (regular (s.chart _ t))
    (TorusTetrad.symmetry _) (sym (J X p))
  exact (derivative s t j).trans (congrFun e j)

theorem gauge (j : Index) : dm X j p = -raise X (clock X) j p := by
  have u : IsUnit (M X p).det := TorusDensitized.unit ((TorusDensitized.det (regular (s.chart _ t))).trans_lt
    (regular (s.chart _ t)))
  have e : M X p *ᵥ C X p = -TorusConnection.div (rate (J X p)) := by
    change M X p *ᵥ -(M X p)⁻¹.mulVec (TorusConnection.div (rate (J X p))) = _
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec]
  rw [derivative s t]
  exact (neg_eq_iff_eq_neg.mp (congrFun e.symm j))

theorem geometric (k : Index) : balance X (ricComponent X) k p = 0 := by
  simp only [balance,contracted s t,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,ricComponent]
  exact sub_eq_zero.mpr (identity s t k)

theorem scalarSmooth : smooth (scalar X) p :=
  (fieldSmooth s.h t).clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 => ℝ) 10)

theorem gradientSmooth (i : Index) : smooth (gradient X i) p :=
  (jetSmooth s.hi s.h t).comp (g := fun x => x (TorusCurrent.slot i) 10) (by fun_prop)

theorem mixed (i j : Index) : diff i (gradient X j) p = diff j (gradient X i) p := by
  have e (a : Index) : gradient X a =ᶠ[𝓝 p] diff a (scalar X) :=
    (nearby s t).mono fun _ h => (scalarDiff s.h h a).symm
  rw [TorusRules.congr (e j),TorusRules.congr (e i),commute (scalarSmooth s t)]

theorem smoothRaise {u : Vector} (a : ∀ j, smooth (u j) p) (i : Index) :
    smooth (raise X u i) p :=
  sum fun j => mul (metric s t i j) (a j)

theorem expand {u : Vector} (a : ∀ j, smooth (u j) p) :
    divergence X u p =
    (∑ j, dm X j p * u j p) + ∑ i, ∑ j, M X p i j * diff i (u j) p := by
  have e (i : Index) : diff i (raise X u i) p =
      (∑ j, diff i (m X j i) p * u j p) + ∑ j, M X p i j * diff i (u j) p := by
    rw [show raise X u i = fun q => ∑ j, m X i j q * u j q from rfl,
      diffSum (fun j => mul (metric s t i j) (a j)),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have v : m X i j = m X j i := funext fun q => symM X q i j
    rw [diffMul (metric s t i j) (a j),← v]
    rfl
  simp only [divergence,e,Finset.sum_add_distrib,dm,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => diff i (m X j i) p * u j p)]

theorem wave (eq : TorusCurrent.wave X p.1) : divergence X (gradient X) p = 0 := by
  have e (i : Index) (q : Event) :
      raise X (gradient X) i q = TorusCurrent.fluxField X q.1 q.2 i := by
    change (M X q *ᵥ w X q) i = (TorusDensitized.vol (G X q) • ((G X q)⁻¹ *ᵥ w X q)) i
    rw [M,metricDensity,TorusDensitized.H,Matrix.smul_mulVec]; rfl
  simp only [divergence,diffAlong (smoothRaise s t (gradientSmooth s t) _),e]
  rw [Fin.sum_univ_succ]
  exact eq p.2

end Gravity.TorusBalance
