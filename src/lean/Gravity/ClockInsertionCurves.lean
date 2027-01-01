module
public import Gravity.ClockLocalInsertions

/-! The limiting clock rate and its time derivative are reconstructed
by integrating the finite identities, including at the endpoint times. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
variable {k : ℕ} {x y : Phase}
open TorusDynamical TorusRealization
open TorusGradient (unit unitPos)
variable {a b c K A : ℝ} {q : ℝ → Modes m} {z : ℝ → Modes k}
variable {v : ∀ m, ℝ → Modes m}
open TorusFromData (Evolution)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusConcrete (model)
variable {n : ℕ} {B : ℝ} {D : Data} {X : Field}
open ClockExperiment (Path)
variable {t : ℝ} {P Q : ∀ m, Modes m → Modes m} {Y W : ℝ → Phase}
open ClockExperiment (Sources finite momentum)
open ClockProbe (Channel)
open ClockCutoff (Mode ratio)
open HarmonicJets (Index)
variable {J : ∀ m, Sources s C m (Bool × Index)}
variable (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
  (tr : FiniteFlow (2*n) (model B h) Z T)
  (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)
  {A₀ : ∀ m, Sources (2*n) (model B h) m (Bool × Index)}
  {Y₀ R₀ : Channel → ℝ → Phase} {G₀ : Mode × Index → ℝ → Phase}
  (loc : Local (2*n) (model B h) A₀ Z T Y₀ R₀ G₀)
include nz sol tr rates loc

theorem boundedBack :
    let C := model B h
    ∃ L : ℝ, ∀ᶠ m in atTop, ∀ i t, t ∈ T.closed →
      ‖back (2*n) C Z T (kick (2*n) C A₀ i) m t‖ ≤ L * ratio i.1 ∧
      ‖back (2*n) C Z T (rate (2*n) C A₀ i) m t‖ ≤ L * ratio i.1 := by
  obtain ⟨K,hK,p⟩ := pullBound h nz sol tr rates
  obtain ⟨L,r⟩ := loc.size
  refine ⟨K*L,?_⟩
  filter_upwards [p,r] with m hm g i t ht
  rw [mul_assoc]
  exact ⟨(hm _ _ ht).trans (mul_le_mul_of_nonneg_left (g i t ht).1 hK),
    (hm _ _ ht).trans (mul_le_mul_of_nonneg_left (g i t ht).2 hK)⟩

theorem impulseCurve (i : Channel) :
    let C := model B h
    ∃ y : ClockProbe.Path T, EqOn y.val (transportBack (2*n) C Z T (Y₀ i)) T.closed ∧
      y.slope = transportBack (2*n) C Z T (R₀ i) := by
  obtain ⟨L,bound⟩ := boundedBack h nz sol tr rates loc
  refine primitive (L := L * ratio i.1) ?_
    (fun _ ht => pullLimit h nz sol tr rates (loc.impulse i) ht)
    (fun _ ht => pullLimit h nz sol tr rates (loc.derivative i) ht)
    (pullContinuous h nz sol tr rates (Nat.zero_le n) (loc.regular i))
  filter_upwards [tr,bound] with m e a
  have d := regularBack _ _ (J := A₀) e i
  exact ⟨d.1,fun t ht => ⟨d.2 t ht,(a i t ht).2⟩⟩

theorem momentumCurve (only : ∀ m k i, (A₀ m).C (k,true,i) = 0) (j : Mode × Index) :
    let C := model B h
    ∃ w : ClockProbe.Path T, EqOn w.val (transportBack (2*n) C Z T (G₀ j)) T.closed ∧
      w.slope = fun t => -transportBack (2*n) C Z T (Y₀ (j.1,true,j.2)) t := by
  let i : Channel := (j.1,true,j.2)
  obtain ⟨L,bound⟩ := boundedBack h nz sol tr rates loc
  obtain ⟨y,eq,_⟩ := impulseCurve h nz sol tr rates loc i
  have c : ContinuousOn y.val T.closed := fun t ht => (y.deriv t ht).continuousAt.continuousWithinAt
  refine primitive (L := L * ratio i.1)
    (D := fun m t => -back (2*n) (model B h) Z T (kick (2*n) (model B h) A₀ i) m t) ?_
    (fun _ ht => pullLimit h nz sol tr rates (loc.vertical j) ht)
    (fun _ ht => (pullLimit h nz sol tr rates (loc.impulse i) ht).neg)
    (c.congr eq.symm).neg
  filter_upwards [tr,bound] with m e a
  have d := regularBack _ _ (J := A₀) e i
  have u : ContinuousOn (back _ _ Z T (kick _ _ A₀ i) m) T.closed :=
    fun t ht => (d.2 t ht).continuousAt.continuousWithinAt
  refine ⟨u.neg,fun t ht => ⟨clockBack _ _ e j (only m _ _) ht,?_⟩⟩
  rw [norm_neg]
  exact (a i t ht).1
end Gravity.ClockTangent
