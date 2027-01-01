module
public import Gravity.ClockSourceOperator
public import Gravity.ClockResponseError

/-! Equal-time functional derivative for a general smooth second-order
jet density, smeared against an arbitrary H⁴ scalar test. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusFrame TorusContinuous
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusTail (smoother)
open TorusGraph (Slot)
open TorusRegularPath (Smooth)
open ClockSource
open scoped RealInnerProductSpace ContDiff
variable {s : ℕ} (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}

def instant : Slab := ⟨0,0,le_rfl,le_rfl⟩

def SmoothData (x : Phase) :=
  Smooth instant.closed (fun _ => x.fst) ∧ Smooth instant.closed (fun _ => x.snd)

def Regular (h : 6 ≤ s) (x : Phase) (F : Jet → ℝ) :=
  ∀ᶠ y in 𝓝 x, ∀ z, ContDiffAt ℝ ∞ F (jet h y z)

theorem background (sm : SmoothData x) (r : Regular h x F) :
    Background h instant.closed (fun _ => x) F :=
  ⟨sm.1,sm.2,fun _ _ => Eventually.of_forall fun _ => r.self_of_nhds⟩

def scalar : H →L[ℝ] C(Torus,ℝ) where
  toFun u := ⟨fun z => realize (by decide : 3 ≤ 4) u z 0,by fun_prop⟩
  map_add' u v := by ext z; simp
  map_smul' a v := by ext z; simp
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (ContinuousLinearMap.proj 0 : Components →L[ℝ] ℝ).continuous.comp
      (((realize (by decide : 3 ≤ 4)).continuous.comp continuous_fst).eval continuous_snd)

def energy (F : Jet → ℝ) (u : H) (x : Phase) :=
  average (scalar u * ClockApprox.fieldOf h F x)

theorem derivative (d : ∀ z, ContDiffAt ℝ ∞ F (jet h x z)) (v : H) (u : Phase) :
    fderiv ℝ (energy h F v) x u =
      ∫ z, scalar v z * row h F x z (jet h u z) ∂volume48 := by
  have e := (TorusComposition.derivative (fun z => (d z).of_le (by simp))).comp x (jet h).hasFDerivAt
  have m := average.hasFDerivAt.comp x (e.const_mul (scalar v))
  unfold energy ClockApprox.fieldOf
  rw [show fderiv ℝ (fun y => average (scalar v * TorusComposition.compose F (jet h y))) x = _
    from m.fderiv]
  apply integral_congr_ae
  filter_upwards with z
  change scalar v z * (TorusComposition.compose (fderiv ℝ F) (jet h x) z) (jet h u z) = _
  rw [TorusComposition.value (fun a => (d a).continuousAt_fderiv (by simp))]
  rfl


def impulse (F : Jet → ℝ) (x : Phase) : H →L[ℝ] Phase :=
  (smoother 2).comp (transfer h 1 F x)

theorem entries (sm : SmoothData x) (r : Regular h x F) (v : H) (i : Outer) (a : Slot) :
    ∀ᵐ z ∂volume48, ∀ j, read 0 (lower 4 (matrices h 1 F x i a v)) z j =
      scalar v z * entry (row h F x z) i a j := by
  have l := TorusBessel.conjugation (smoothField h (background h sm r) i a) instant.zero 2 v
  filter_upwards [TorusMultiplication.action (fieldAt h i a F x) (lower 4 v),
    readRealization (by decide : 3 ≤ 4) v] with z hz y
  intro j
  change read 0 (lower (2*2) (matrices h 1 F x i a v)) z j =
    realize (by decide : 3 ≤ 4) v z 0 * _
  unfold matrices
  rw [l,hz,coefficientValue h r.self_of_nhds,y]

theorem generates (sm : SmoothData x) (r : Regular h x F) (v : H) (w : Phase) :
    symplectic 0 (impulse h F x v) (smoother s w) = fderiv ℝ (energy h F v) x w := by
  let A := fun i a => matrices h 1 F x i a v
  change symplectic 0 (smoother 2 (combine A)) _ = _
  rw [combineApply,adjoint 2 (show 1 ≤ s by omega),derivative h r.self_of_nhds]
  let f := fun i a z => ∑ j, read 0 (lower 4 (A i a)) z j *
    read 0 (jetSlot s w i a) z j
  have ok (i : Outer) (a : Slot) : Integrable (f i a) volume48 := (TorusSynthesis.inner _ _).1
  have eq (i : Outer) (a : Slot) :
      ⟪lower 4 (A i a),jetSlot s w i a⟫ = ∫ z, f i a z ∂volume48 :=
    (TorusSynthesis.inner _ _).2
  simp_rw [eq]
  have a (i : Outer) : Integrable (fun z => ∑ j, f i j z) volume48 :=
    integrable_finsetSum _ fun j _ => ok i j
  have b (i : Outer) : (∑ j, ∫ z, f i j z ∂volume48) = ∫ z, ∑ j, f i j z ∂volume48 :=
    (integral_finsetSum _ fun j _ => ok i j).symm
  simp_rw [b]
  rw [← integral_finsetSum _ (fun i _ => a i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (entries h sm r v i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (readJet h w i))] with z l u
  rw [expand]
  simp only [f,A,l,u,Finset.mul_sum,mul_assoc]

end Gravity.ClockStatic
