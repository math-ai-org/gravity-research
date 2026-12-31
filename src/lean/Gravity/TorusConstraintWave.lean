module
public import Gravity.TorusStressBalance

/-! Constraint propagation in divergence form. In particular the
nonlinear correction is retained in the flux. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusConstraintWave
open TorusSpacetime TorusPartial TorusCoordinateField TorusBianchi
open TorusRicci TorusRules TorusBalance TorusStressBalance Filter
open HarmonicJets (Index)
open scoped Topology

def Regular (U : Tensor) (p : Event) := ∀ i j, smooth (U i j) p
def combine (a b : ℝ) (U V : Tensor) (i j : Index) (q : Event) :=
  a * U i j q + b * V i j q

theorem regular {U V : Tensor} {p : Event} (u : Regular U p) (v : Regular V p) (a b : ℝ) :
    Regular (combine a b U V) p :=
  fun i j => add (mul (constant a) (u i j)) (mul (constant b) (v i j))

theorem linear {U V : Tensor} {p : Event} (u : Regular U p) (v : Regular V p)
    (a b : ℝ) (X : Field) (k : Index) :
    balance X (combine a b U V) k p = a * balance X U k p + b * balance X V k p := by
  have e (r i j : Index) : diff r (combine a b U V i j) p =
      a * diff r (U i j) p + b * diff r (V i j) p := by
    unfold combine
    rw [diffAdd (mul (constant a) (u i j)) (mul (constant b) (v i j)),
      coeff (u i j),coeff (v i j)]
  have f (c x y : ℝ) : c * (a*x + b*y) = a*(c*x) + b*(c*y) := by ring
  simp only [balance,e,combine,f,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem localize {U V : Tensor} {p : Event} (e : ∀ᶠ q in 𝓝 p, ∀ i j, U i j q = V i j q)
    (X : Field) (k : Index) : balance X U k p = balance X V k p := by
  have m (i j r : Index) : diff r (U i j) p = diff r (V i j) p :=
    TorusRules.congr (e.mono (fun _ h => h i j)) r
  simp only [balance,m,e.self_of_nhds]

def wave (X : Field) (p : Event) :=
  ∀ k, divergence X (shrink (clock X) k) p = 0

theorem propagation {X : Field} {I : Set ℝ} {B : ℝ} {p : Event}
    (nz : B ≠ 0) (s : Region I X) (t : p.1 ∈ I)
    (eq : TorusCurrent.wave X p.1)
    (r : ∀ᶠ q in 𝓝 p, TorusReduced.equation B X q) : wave X p := by
  intro k
  have a : Regular (strain (clock X)) p := fun i j =>
    add ((clockSmooth s t j).diff i) ((clockSmooth s t i).diff j)
  have b : Regular (square (clock X)) p := fun i j => mul (clockSmooth s t i) (clockSmooth s t j)
  have c : Regular (square (gradient X)) p := fun i j =>
    mul (gradientSmooth s t i) (gradientSmooth s t j)
  let U := combine (1/2) (-1/2) (strain (clock X)) (square (clock X))
  have e : ∀ᶠ q in 𝓝 p, ∀ i j, ricComponent X i j q =
      combine 1 (1/(2*B)) U (square (gradient X)) i j q := by
    filter_upwards [r] with q h
    intro i j
    have g := h i j
    unfold TorusReduced.correction at g
    simp only [ricComponent,U,combine,strain,square,gradient]
    field_simp
    linear_combination 2 * g
  have law := geometric s t k
  rw [localize e X k,linear (regular a b _ _) c,linear a b,TorusStressBalance.scalar s t eq] at law
  linear_combination law - (gaugeBalance s t k) / 2

theorem interior {X : Field} {I : Set ℝ} {B : ℝ} {T : Slab}
    (nz : B ≠ 0) (s : Region I X) (j : T.closed ⊆ I)
    (eq : ∀ t, t ∈ T.closed → TorusFieldLimit.Equations B X t) (p : Event) (ht : p.1 ∈ T.core) :
    wave X p := by
  refine propagation nz s (j (Set.Ioo_subset_Icc_self ht)) (eq _ (Set.Ioo_subset_Icc_self ht)).1 ?_
  filter_upwards [(continuousAt_fst (isOpen_Ioo.mem_nhds ht))] with q hq
  exact (eq q.1 (Set.Ioo_subset_Icc_self hq)).2 q.2

end Gravity.TorusConstraintWave
