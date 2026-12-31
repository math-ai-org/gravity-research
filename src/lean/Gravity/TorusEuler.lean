module
public import Gravity.TorusMomentumPath

/-! Weak Euler–Lagrange equation of the local density, tested by
time-independent spatial variations. No canonical momentum, Hamiltonian
vector field or cutoff trajectory occurs in the equation. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEuler
open TorusModes TorusParseval TorusLocal TorusSpacetime TorusTetrad
open TorusMomentumPath TorusRegularPath TorusCoefficients MeasureTheory Filter Set
open TorusConcrete (model region atlas)
open scoped ContDiff Topology

variable {s : ℕ} {I : Set ℝ} {X : TorusSpacetime.Field} {t : ℝ} (B : ℝ) (hs : 6 ≤ s)

def regular (I : Set ℝ) (X : TorusSpacetime.Field) := ∀ r ∈ I, ∀ z, chart (X r z)

def variation (B : ℝ) (hs : 3 ≤ s) (X : TorusSpacetime.Field) (t : ℝ) (w : Args) :=
  ∫ z, fderiv ℝ (integrand B localFrame) (jet X t z) (sample hs w z) ∂volume48

def Weak (B : ℝ) (hs : 3 ≤ s) (X : TorusSpacetime.Field) (t : ℝ) :=
  ∀ w : H, HasDerivAt (fun r => variation B hs X r (0,lower 1 w))
    (variation B hs X t (w,0)) t

theorem inside (h : TorusSpacetime.Smooth I X) (d : regular I X) (ht : t ∈ I) :
    state s X t ∈ region (order hs) := by
  intro z
  rw [original _ h ht]
  exact d t ht z

theorem firstVariation (nz : B ≠ 0) (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (d : regular I X) (ht : t ∈ I) (w : Args) :
    fderiv ℝ (TorusLegendre.action s (model B hs)) (state s X t,speed (state s X) t) w =
      variation B (order hs) X t w := by
  let A := atlas hs nz
  let y := (state s X t,speed (state s X) t)
  have r : y.1 ∈ A.region := inside hs h d ht
  have g := TorusLocalAtlas.generated (TorusConcrete.generated hs nz)
  have reg (z : Torus) : ContDiffAt ℝ 1 (integrand B localFrame) (sample (order hs) y z) :=
    (TorusSmoothDensity.density B (TorusTetrad.regular (r z)).2).of_le (by simp)
  have openSet : IsOpen {p : Args | p.1 ∈ A.region} := A.openRegion.preimage continuous_fst
  have a := TorusLegendre.smoothAction s (model B hs)
    (interior_subset (TorusDensity.regular A nz r)) y.2
  have e : ∀ᶠ p : Args in 𝓝 y, TorusLegendre.action s (model B hs) p =
      ∫ z, integrand B localFrame (sample (order hs) p z) ∂volume48 := by
    filter_upwards [openSet.mem_nhds (show y ∈ {p : Args | p.1 ∈ A.region} from r)] with p hp
    exact localIntegral (order hs) A g p hp
  refine (TorusDifferentiation.derivative (S := sample (order hs)) reg
    (a.differentiableAt (by simp)) e w).trans ?_
  unfold variation
  apply integral_congr_ae
  filter_upwards with z
  rw [show sample (order hs) y z = jet X t z from TorusSpacetime.sampleValue _ h hI ht z]

theorem momentumPair (nz : B ≠ 0) (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (d : regular I X) (ht : t ∈ I) (w : H) :
    variation B (order hs) X t (0,w) = pair s (canonical B hs (state s X) t) w := by
  rw [← firstVariation B hs nz hI h d ht]
  exact TorusLegendre.momentum s (model B hs)
    (interior_subset (TorusDensity.regular (atlas hs nz) nz (inside hs h d ht))) _ _


theorem canonicalLaw (nz : B ≠ 0) (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (d : regular I X) (ht : t ∈ I) (law : Weak B (order hs) X t) (w : H) :
    pair s (rate (canonical B hs (state s X)) t) (lower 1 w) =
      variation B (order hs) X t (w,0) := by
  have p := TorusMomentumPath.smooth hs B (smoothState h s) fun _ hr => inside hs h d hr
  have e := ((pair s).flip (lower 1 w)).hasFDerivAt.comp_hasDerivAt t (temporal p ht)
  apply e.unique
  apply (law w).congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds ht] with r hr
  exact (momentumPair B hs nz hI h d hr (lower 1 w)).symm

theorem hamilton (nz : B ≠ 0) (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (d : regular I X) (ht : t ∈ I) (law : Weak B (order hs) X t) (w : Phase) :
    symplectic s (tangent B hs (state s X) t) w =
      TorusConsistency.dH s (model B hs) (phase B hs (state s X) t) w := by
  let x := state s X
  let y := phase B hs x t
  let C := model B hs
  have a : TorusLegendre.admissible s C y.fst :=
    interior_subset (TorusDensity.regular (atlas hs nz) nz (inside hs h d ht))
  have e := LegendreFlow.derivative _ (TorusLegendre.regular s C (x := y) a) w
  refine Eq.trans ?_ e.symm
  change pair s w.snd (speed x t) - pair s (rate (canonical B hs x) t) (lower 1 w.fst) =
    pair s w.snd (TorusLegendre.velocity C y) -
      fderiv ℝ (TorusLegendre.action s C) (x t,TorusLegendre.velocity C y) (w.fst,0)
  have v : TorusLegendre.velocity C y = speed x t := velocity hs B nz (inside hs h d ht)
  rw [v]
  exact congrArg (fun b => pair s w.snd (speed x t) - b)
    ((canonicalLaw B hs nz hI h d ht law w.fst).trans (firstVariation B hs nz hI h d ht _).symm)

theorem reference {T : Slab} (nz : B ≠ 0) (hI : IsOpen I) (J : T.closed ⊆ I)
    (h : TorusSpacetime.Smooth I X) (d : regular I X)
    (law : ∀ r, r ∈ T.closed → Weak B (order hs) X r) :
    TorusRealization.Reference s (model B hs) (atlas hs nz)
      (phase B hs (state s X)) (tangent B hs (state s X)) T ∧
    TorusFamilies.Smooth T.closed (TorusLocalAtlas.samples (order hs) (model B hs)
      (phase B hs (state s X))) := by
  have a : TorusRegularPath.Smooth T.closed (state s X) :=
    fun r hr => smoothState h s r (J hr)
  have b r (hr : r ∈ T.closed) := inside hs h d (J hr)
  exact ⟨TorusMomentumPath.reference hs B nz a b
    (fun r hr => hamilton B hs nz hI h d (J hr) (law r hr)),
    fields hs B nz a b⟩
end Gravity.TorusEuler
