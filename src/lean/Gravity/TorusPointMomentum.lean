module
public import Gravity.TorusObservation

/-! Recover the velocity derivative of the local density from the
canonical Fourier momentum. Smooth scalar profiles test each of the
eleven components independently. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPointMomentum
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusContinuous TorusCoefficients TorusChain TorusFirstVariation
open TorusMomentumPath TorusFrame TorusSpacetime TorusProfiles TorusBlocks
open TorusParseval (Torus volume48)
open TorusHamiltonian (mom)
open MeasureTheory Filter Set
open scoped Topology Matrix ContDiff

variable {s : ℕ} {I : Set ℝ} {X : TorusSpacetime.Field} {t B : ℝ}

theorem test (hs : 3 ≤ s) {f : Profile} (hf : Test f) (v : Components) :
    ∃ w : H, ∀ z, position hs w z = f z • v := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let Y : TorusSpacetime.Field := fun _ => L.compLeftContinuous ℝ Torus f
  have a : TorusSpacetime.Smooth univ Y := by
    intro r _
    exact (L.compLeftContinuous ℝ Torus).contDiff.contDiffAt.comp
      (r,(0:ScalarLocalization.Patch)) (hf.comp (f := Prod.snd) (r,(0:ScalarLocalization.Patch)) contDiffAt_snd)
  refine ⟨state s Y 0,fun z => ?_⟩
  rw [original hs a (mem_univ (0:ℝ))]
  rfl

theorem integral (hs : 3 ≤ s) (p w : H) : pair s p w =
    ∫ z, realize hs p z ⬝ᵥ realize hs w z ∂volume48 := by
  rw [(TorusParseval.work s p w).2]
  apply integral_congr_ae
  filter_upwards [represents hs p,represents hs w] with z a b
  change _ = field s p z ⬝ᵥ field s w z
  rw [a,b]
  rfl

theorem point (h : 6 ≤ s) (nz : B ≠ 0) (o : IsOpen I) (u : TorusSpacetime.Smooth I X)
    (r : TorusEuler.regular I X) (t0 : t ∈ I) (v : Components) (z : Torus) :
    localForm B X t z (put none v) = mom (order h) (TorusDynamical.lift B h X t) z ⬝ᵥ v := by
  let p := canonical B h (state s X) t
  have a : Continuous (fun y => localForm B X t y (put none v)) := by
    have e (y : Torus) := atZero B r t0 y
    simp only [← e]
    exact (base B X t).continuous.clm_apply continuous_const
  have b : Continuous (fun y => realize (order h) p y ⬝ᵥ v) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (realize (order h) p).continuous).mul continuous_const
  apply TorusIdentification.unique a b _ z
  intro f hf
  obtain ⟨w,e⟩ := test (order h) hf v
  have g := TorusEuler.momentumPair B h nz o u r t0 (lower 1 w)
  rw [integral (order h),TorusEuler.variation,TorusWeakForm.timeTest] at g
  refine Eq.trans ?_ (g.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change f y * localForm B X t y (put none v) =
        localForm B X t y (put none (position (order h) w y))
      rw [e,map_smul,map_smul,smul_eq_mul]
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change realize (order h) p y ⬝ᵥ position (order h) w y = _
      rw [e,dotProduct_smul,smul_eq_mul]

theorem spatial (h : 6 ≤ s) (o : IsOpen I) (u : TorusSpacetime.Smooth I X) (t0 : t ∈ I)
    (z : Torus) (i : Fin 3) :
    TorusSiteRead.d (order h) (TorusDynamical.lift B h X t) z i =
      TorusJetDensity.tangent (jet X t z) i.succ := by
  rw [← sampleValue (order h) u o t0]
  rfl

end Gravity.TorusPointMomentum
