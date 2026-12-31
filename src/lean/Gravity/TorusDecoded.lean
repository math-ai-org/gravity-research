module
public import Gravity.TorusRestricted
public import Gravity.TorusSobolevLimit

noncomputable section
@[expose] public section
namespace Gravity.TorusDecoded
open TorusModes TorusDynamical TorusEmbedding TorusSobolevLimit Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusLegendre (Coefficients)
open TorusSpacetime (Field)
open TorusLimit (Apparatus Joint)
open TorusCoefficients (order)

variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {s : ℕ} {C : Coefficients}
  (h : 6 ≤ s) (L : ∀ m, Apparatus s C m) (init : ∀ m, Modes m)

def position : Phase →L[ℝ] TorusContinuous.Fields :=
  (TorusChain.position (order h)).comp (WithLp.fstL 2 ℝ H H)

def experiment (m j : ℕ) (t : ℝ) :=
  position h (embed s m (TorusDecode.decode (L m) j (init m) t))

def field : Field := fun t =>
  limUnder atTop (fun m => experiment h L init m (copies (L m)) t)

variable {X : Field} {T : Slab} {B : ℝ} {I : Set ℝ} {Z : ∀ m, ℝ → Modes m}

theorem uniform (start : ∀ m, Z m 0 = init m) (close : Joint s C L Z (lift B h X) T)
    (u : TorusSpacetime.Smooth I X) (j : T.closed ⊆ I) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ J, copies (L m) ≤ J →
      ∀ t, t ∈ T.closed → dist (experiment h L init m J t) (X t) < ε := by
  intro ε p
  obtain ⟨δ,d,b⟩ := Metric.uniformContinuous_iff.mp (position h).uniformContinuous ε p
  filter_upwards [close δ d] with m f
  intro J a t r
  have e : position h (lift B h X t) = X t := TorusSpacetime.original (order h) u (j r)
  rw [← e,experiment,← start]
  apply b
  rw [dist_eq_norm]
  exact (f J ((large _).trans (by exact_mod_cast a)) t r).2

theorem identifies (start : ∀ m, Z m 0 = init m) (close : Joint s C L Z (lift B h X) T)
    (u : TorusSpacetime.Smooth I X) (j : T.closed ⊆ I) :
    EqOn (field h L init) X T.closed := by
  intro t ht
  apply Tendsto.limUnder_eq
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [uniform h L init start close u j ε p] with m f using f _ le_rfl t ht

def Output (T : Slab) (κ : ℝ) (X : Field) :=
  EqOn (field h L init) X T.closed ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ J, copies (L m) ≤ J →
    ∀ t, t ∈ T.closed → dist (experiment h L init m J t) (field h L init t) < ε) ∧
  (T.lo < T.hi → ∀ t, t ∈ T.closed → TorusRestricted.Laws T κ (field h L init) t)

theorem output {κ : ℝ} {N β} (start : ∀ m, Z m 0 = init m)
    (close : Joint s C L Z (lift B h X) T) (hi : IsOpen I)
    (u : TorusSpacetime.Smooth I X) (j : T.closed ⊆ I) (a : TorusRecovery.SplitField I X N β)
    (e : ∀ t, t ∈ T.closed → TorusEinsteinLimit.Laws κ X t) : Output h L init T κ X := by
  have eq := identifies h L init start close u j
  refine ⟨eq,?_,fun pos t ht => TorusRestricted.laws pos eq hi u j a ht (e t ht)⟩
  intro ε p
  filter_upwards [uniform h L init start close u j ε p] with m f
  intro J b t ht
  rw [eq ht]
  exact f J b t ht

end Gravity.TorusDecoded
