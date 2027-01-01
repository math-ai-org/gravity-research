module
public import Gravity.ClockPotentialMatch

/-! Configuration readings on local sections. Only the support of the
lapses needs to stay in the momentum chart. The parameter allows the
metric to vary while the canonical covector is held fixed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}

structure Chart (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  b : ℝ → Patch → B
  continuous : Continuous (Function.uncurry b)
  smooth : ∀ t, ContDiff ℝ ∞ (b t)
  g : ℝ → Geometry
  W : Set (B × X)
  opened : IsOpen W

namespace Chart
variable (c : Chart B)

def defect (J : Prolongation B) (H : B → X → ℝ) (t : ℝ) (N M : Patch → ℝ) (P : Patch → X) :=
  J.defect H (c.b t) N M ((c.g t).shift N M) P

def fiber (x : Patch) := {w | (c.b 0 x,w) ∈ c.W}

structure Reads (J : Prolongation B) (H : B → X → ℝ) (O : Set Patch) : Prop where
  openSet : IsOpen O
  smooth : ContDiffOn ℝ ∞ (Function.uncurry H) c.W
  rest : ∀ᶠ t in 𝓝 0, ∀ y, Regular H (c.b t y)
  zero : ∀ x ∈ O, 0 ∈ c.fiber x
  connected : ∀ x ∈ O, IsPreconnected (c.fiber x)
  configuration : ∀ᶠ t in 𝓝 0, ∀ U ⊆ O, ∀ N M, test U N → test U M →
    ∀ P Q : Patch → X, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
      (∀ y ∈ U, (c.b t y,P y) ∈ c.W) →
        HasDerivAt (fun s : ℝ => c.defect J H t N M (P + s • Q)) 0 0

def agree (J : Prolongation B) (H : B → X → ℝ) (x : Patch) (P Q : Patch → X) :=
  ∃ U ∈ 𝓝 x, ∀ᶠ t in 𝓝 0, ∀ N M, test U N → test U M →
    c.defect J H t N M P = c.defect J H t N M Q

theorem restrict {U V : Set Patch} (h : V ⊆ U) (n : test V N) : test U N :=
  ⟨n.1,n.2.1,fun y hy => n.2.2 y (mt (@h y) hy)⟩

theorem reverse (a : c.agree J H x P Q) : c.agree J H x Q P := by
  obtain ⟨U,u,h⟩ := a
  refine ⟨U,u,?_⟩
  filter_upwards [h] with t ht
  exact fun N M n m => (ht N M n m).symm

theorem join (a : c.agree J H x P Q) (d : c.agree J H x Q R) : c.agree J H x P R := by
  obtain ⟨U,u,h⟩ := a
  obtain ⟨V,v,g⟩ := d
  refine ⟨U ∩ V,inter_mem u v,?_⟩
  filter_upwards [h,g] with t ht gt
  intro N M n m
  exact (ht N M (restrict inter_subset_left n) (restrict inter_subset_left m)).trans
    (gt N M (restrict inter_subset_right n) (restrict inter_subset_right m))

end Chart

end Reading
end Gravity.ClockRecursion
