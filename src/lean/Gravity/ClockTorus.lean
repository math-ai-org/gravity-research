module
public import Gravity.ClockCoordinates
public import Gravity.TorusFromData

/-! Decode the torus fields on any concentrating preparation for the
rotated apparatus of Theorem 1.1, including the squeezed states. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson ClockPackets TorusModes TorusEmbedding TorusLimit
open TorusCauchyLimit (coupling)
open TorusDynamical (FiniteFlow device)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open scoped ComplexInnerProductSpace
variable {S P : ℕ → Type} [∀ m, Fintype (S m)] [∀ m, DecidableEq (S m)]
  [∀ m, TopologicalSpace (P m)] {T : Slab}

section
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {s : ℕ}
  {C : TorusLegendre.Coefficients} (D : ∀ m, Apparatus s C m)
  (A : ∀ m, Device (S m) (Fin (D m).m) (P m))

def observed (h : 6 ≤ s) (u : ∀ m, Family (S m)) (m J : ℕ) (t : ℝ) :=
  TorusDecoded.position h (embed s m (decode (D m) (A m) (u m) J t))

theorem phase {Z : ∀ m, ℝ → Modes m} {U : ℝ → Phase} (flow : FiniteFlow s C Z T)
    (limit : TorusRealization.Spectral s U Z T)
    (align : ∀ᶠ m in atTop, Aligned (D m) (A m) (Z m 0))
    {u : ∀ m, Family (S m)} (hu : ∀ m, prepared (A m) (u m))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
      ‖embed s m (decode (D m) (A m) (u m) J t) - U t‖ < ε := by
  let L := resolution s C
  filter_upwards [flow,align,TorusOrders.uniform limit _ (half_pos he)] with m sol eq near
  filter_upwards [reconstruct (D m) (A m) sol (L.regular m) (L.smooth m) eq (hu m)
    (embed s m) (half_pos he)] with J e t ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (embed s m (Z m t)) _).trans_lt
    ((add_lt_add (e t ht) (near t ht)).trans_eq (add_halves _))
end

theorem physical {g : ℝ} {n : ℕ} (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    {X : Field} (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let D := device (2*n) (TorusConcrete.model B h)
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    ∀ A : ∀ m, Device (S m) (Fin (D m).m) (P m),
    (∀ᶠ m in atTop, Aligned (D m) (A m) (init m)) →
    ∀ u : ∀ m, Family (S m), (∀ m, prepared (A m) (u m)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
      dist (observed D A h u m J t) (X t) < ε := by
  let inst := TorusSpinAxes.setup hg
  obtain ⟨_,_,_,_,run⟩ := TorusTheorem.realization hg n h
  obtain ⟨I,N,β,i,j,v,a,r,e⟩ := sol
  obtain ⟨Z,start,_,_,dyn,_⟩ := run d adm X I T N β i j v a r e
  intro B D init A align u hu ε he
  obtain ⟨δ,pos,k⟩ := Metric.uniformContinuous_iff.mp (TorusDecoded.position h).uniformContinuous ε he
  have matchZ : ∀ᶠ m in atTop, Aligned (D m) (A m) (Z m 0) := by
    filter_upwards [align] with m hm
    rw [start]
    exact hm
  have sm := (TorusPointwise.equivalence I X).mp v
  filter_upwards [phase D A dyn.finite dyn.spectral matchZ hu pos] with m hm
  filter_upwards [hm] with J hj t ht
  have same : TorusDecoded.position h (lift B h X t) = X t :=
    TorusSpacetime.original (TorusCoefficients.order h) sm (j ht)
  rw [← same]
  apply k
  rw [dist_eq_norm]
  exact hj t ht

end Gravity.ClockDecode
