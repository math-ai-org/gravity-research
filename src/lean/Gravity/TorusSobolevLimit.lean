module
public import Gravity.TorusCopyRate

/-! Lifting to the graph of the spatial derivative gives a single
Sobolev norm for the fields, the momenta and the three gradients.
The same sequence of copy counts works at all fixed orders. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSobolevLimit
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusLegendre TorusLimit TorusOrders
open TorusTail Filter
open scoped Topology

variable {s : ℕ} {C : Coefficients}
def copies {m : ℕ} (D : Apparatus s C m) := m + 1 + ⌈TorusDecode.count D⌉₊

theorem large {m : ℕ} (D : Apparatus s C m) : TorusDecode.count D ≤ (copies D : ℝ) := by
  rw [copies,Nat.cast_add]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))

def Uniform (D : ∀ m, Apparatus s C m) (Z : ∀ m, ℝ → Modes m)
    (U : ℝ → Phase) (T : Slab) :=
  Tendsto (fun m => copies (D m)) atTop atTop ∧
  ∀ r : ℕ, ∃ W : ℝ → Phase, (∀ t, t ∈ T.closed → smoother r (W t) = smoother s (U t)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ t, t ∈ T.closed →
      ‖TorusGraph.lift (embed r m (Z m t)) - TorusGraph.lift (W t)‖ < ε ∧
      ∀ J, copies (D m) ≤ J →
        ‖TorusGraph.lift (embed r m (TorusDecode.decode (D m) J (Z m 0) t)) -
          TorusGraph.lift (W t)‖ < ε

theorem uniform {D : ∀ m, Apparatus s C m} {Z : ∀ m, ℝ → Modes m}
    {U : ℝ → Phase} {T : Slab} (e : All D U Z T) : Uniform D Z U T := by
  refine ⟨tendsto_atTop_mono (f := id) (fun m => ?_) tendsto_id,?_⟩
  · change m ≤ m + 1 + _
    omega
  intro r
  obtain ⟨W,eq,p,q⟩ := e r
  refine ⟨W,eq,fun ε h => ?_⟩
  filter_upwards [TorusOrders.uniform p ε h,q ε h] with m f g
  intro t ht
  simp only [← map_sub,TorusGraph.iso]
  exact ⟨f t ht,fun J j => g J ((large _).trans (by exact_mod_cast j)) t ht⟩

end Gravity.TorusSobolevLimit
