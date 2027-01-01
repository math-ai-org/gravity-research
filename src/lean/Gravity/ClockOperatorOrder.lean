module
public import Gravity.ClockLocalLimit
public import Gravity.ClockTangentSeed

/-! Compatibility across Sobolev orders follows from the finite
matrices. No convergence of weak solutions is needed for this step. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}
open ClockHamilton Realization SpinRealization TorusLimit
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s m r : ℕ} {C : Coefficients} {Z : ∀ m, ℝ → Modes m}
  {U V W : ℝ → Phase} {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical (FiniteFlow)
open TorusRealization (Spectral)
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusConcrete (model)
variable {B : ℝ} {D : Data} {R : Field}
open TorusParseval (K volume48)
open TorusParseval (Torus)
open TorusContinuous (realize)
open TorusCoefficients (average)
open ClockLocal (Jet jet)
open ClockSource (reading Background mode)
open ClockCutoff (ratio)
open MeasureTheory
variable (h : 6 ≤ s) {f : Jet → ℝ} {k : K}
open ClockSource (rate)
variable {P Q : Family} {a : K → ℝ → Phase} {d : ℕ}
open ClockSource (adm gauge)
open TorusCoefficients (order)
open HarmonicJets (Index)
open ClockLocal (cutoff)
open SpatialEnergy (Op)
variable {L : ℕ → ℝ → Op Phase} {p : ℕ → ℝ → Form} {q : ℝ → Form}
  {M : ℝ → Op Phase} {b : K → ℝ → Phase}

theorem limitFilter {x : Phase} {y : ℕ → Phase} (h : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun m => TorusModes.filter m (y m)) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun m =>
    (dist_triangle _ (TorusModes.filter m x) _).trans
      (add_le_add (nonexpansive m (y m) x) le_rfl)) ?_
  simpa only [dist_self,add_zero] using
    (h.dist (tendsto_const_nhds (x := x))).add
      ((filterApprox x).dist (tendsto_const_nhds (x := x)))

theorem Operators.limit (u : Operators s C T U L) (ht : t ∈ T.closed) (r : ℕ) (x : Phase) :
    Tendsto (fun m => embed r m (matrix s m (TorusTaylor.hessian s C (U t))
      (project (r+1) m x))) atTop (𝓝 (L r t x)) := by
  simp only [u.law r _ _ ht]
  exact limitFilter (((L r t).continuous.tendsto _).comp (ClockLocal.projectLimit (seed (r+1) x)))

theorem Operators.lower (u : Operators s C T U L) (ht : t ∈ T.closed) (r j : ℕ) (x : Phase) :
    smoother j (L (r+j) t x) = L r t (smoother j x) := by
  have e := ((smoother j).continuous.tendsto _).comp (u.limit ht (r+j) x)
  simp only [Function.comp_def,TorusOrders.lowerEmbed,show r+j+1 = r+1+j by omega,
    ← ClockTangent.projectLower (r+1) j] at e
  exact tendsto_nhds_unique e (u.limit ht r (smoother j x))

def RegularSeed (x : Phase) := ∀ j, ∃ y, smoother j y = x

theorem RegularSeed.sub {x y : Phase} (a : RegularSeed x) (b : RegularSeed y) :
    RegularSeed (x-y) := by
  intro j
  obtain ⟨z,h⟩ := a j
  obtain ⟨w,k⟩ := b j
  exact ⟨z-w,by rw [map_sub,h,k]⟩

theorem RegularSeed.of_lower {x : Phase} (d : ℕ) (a : RegularSeed (smoother d x)) :
    RegularSeed x := by
  intro j
  obtain ⟨y,h⟩ := a (d+j)
  exact ⟨y,TorusOrders.injective d (by rw [← TorusOrders.add,h])⟩

theorem RegularSeed.map {x : Phase} (a : RegularSeed x) (u : Operators s C T U L)
    (ht : t ∈ T.closed) (r : ℕ) : RegularSeed (L r t x) := by
  intro j
  obtain ⟨y,e⟩ := a j
  exact ⟨L (r+j) t y,by rw [u.lower ht,e]⟩

theorem RegularSeed.drop {x : Phase} (a : RegularSeed x) (d : ℕ) :
    RegularSeed (smoother d x) := by
  intro j
  obtain ⟨y,e⟩ := a j
  exact ⟨smoother d y,by rw [← TorusOrders.add,add_comm,TorusOrders.add,e]⟩

end Gravity.ClockApprox
