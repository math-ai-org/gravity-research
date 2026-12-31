module
public import Gravity.TorusSiteRead

/-! One integer stencil for an entire compact regular phase range.
The origin, heat time, reference and phase scale are fixed before
the observations. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusInstrument
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open GraphNetwork GraphPeriodic GraphStencil GraphSites GraphProtocol
open GraphApparatus GraphCutoff GraphLimit TorusModes TorusSiteRead
open TorusParseval (Torus)
open TorusLegendre (Coefficients)
open TorusLimit (Apparatus)
open Set Filter
open scoped Matrix.Norms.Operator
open scoped Topology ContDiff Matrix

variable {s : ℕ} {C : Coefficients} (h : 3 ≤ s) (B : ℝ)
  {K : Set Phase} {D : ∀ m, Apparatus s C m}

def Covers (F : Stencil) (K : Set Phase) :=
  ∀ x ∈ K, ∀ z, ∀ᶠ Y in 𝓝 (q h x z)⁻¹, Good F Y

theorem stencil (k : IsCompact K) (a : ∀ x ∈ K, regular h x) :
    ∃ F, Covers h F K := by
  let f := fun y : Phase × Torus => (q h y.1 y.2)⁻¹
  have c : ContinuousOn f (K ×ˢ univ) := fun y hy => (joint h (a _ hy.1) _).continuousWithinAt
  obtain ⟨F,e⟩ := make ((k.prod isCompact_univ).image_of_continuousOn c) (by
    rintro _ ⟨y,hy,rfl⟩
    exact (good h (a _ hy.1) y.2).2)
  exact ⟨F,fun x hx z => e _ ⟨(x,z),⟨hx,mem_univ _⟩,rfl⟩⟩

abbrev Settings := ∀ n, Setting (Node n)
abbrev Readers := ∀ n, Reader (Node n)

def Configured (D : ∀ m, Apparatus s C m) (K : Set Phase) (F : Stencil)
    (z : Torus) (n : ℕ) (u : Setting (Node n)) (R : Reader (Node n)) :=
  (∀ x ∈ K, Ready (net (mesh n) F) u (TorusSiteRead.observe h B z n x)) ∧
  Measures D R (net (mesh n) F) u (TorusSiteRead.observe h B z n) K

theorem configure (l : ∀ m, 0 < m → TorusMeasurement.Logical (D m))
    (k : IsCompact K) (a : ∀ x ∈ K, regular h x)
    {F : Stencil} (c : Covers h F K) (z : Torus) (n : ℕ) (d : Fine (mesh n) F) :
    ∃ u R, Configured h B D K F z n u R := by
  let P := TorusSiteRead.observe h B z n
  have p : ContinuousOn P K := fun x hx =>
    (TorusSiteRead.smooth h B z n (a x hx)).self_of_nhds.continuousAt.continuousWithinAt
  obtain ⟨u,w⟩ := GraphNetwork.fixed d (zero n) (k.image_of_continuousOn p) (by
    rintro _ ⟨x,hx,rfl⟩ i
    change IsUnit (site (sampleMetric (q h x) z n) i) ∧
      ∀ᶠ Y in 𝓝 (site (sampleMetric (q h x) z n) i)⁻¹, Good F Y
    rw [exactSite (sym h x)]
    exact ⟨(good h (a x hx) _).1.2,c x hx _⟩)
  have r (x) (hx : x ∈ K) := w _ (mem_image_of_mem P hx)
  obtain ⟨R,m⟩ := measure l (P := P) k fun x hx =>
    ⟨r _ hx,TorusSiteRead.smooth h B z n (a _ hx)⟩
  exact ⟨u,R,r,m⟩

theorem plan (l : ∀ m, 0 < m → TorusMeasurement.Logical (D m))
    (k : IsCompact K) (a : ∀ x ∈ K, regular h x) :
    ∃ F, Covers h F K ∧ ∀ z, ∃ u : Settings, ∃ R : Readers,
    ∀ᶠ n in atTop, Configured h B D K F z n (u n) (R n) := by
  obtain ⟨F,c⟩ := stencil h k a
  refine ⟨F,c,fun z => ?_⟩
  have j (n : ℕ) : ∃ u R, Fine (mesh n) F → Configured h B D K F z n u R := by
    by_cases e : Fine (mesh n) F
    · obtain ⟨u,R,b⟩ := configure h B l k a c z n e
      exact ⟨u,R,fun _ => b⟩
    exact ⟨⟨zero n,0,0⟩,fun _ _ _ _ _ => 0,fun r => (e r).elim⟩
  choose u R b using j
  exact ⟨u,R,(fine F).mono b⟩

end Gravity.TorusInstrument
