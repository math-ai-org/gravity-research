module
public import Gravity.TorusTheorem

/-! The decoder takes the coupling, resolution parameter and Cauchy data.
A smooth evolution is needed only as an existence hypothesis in the
proof. Any two such evolutions coincide on the interval. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFromData
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusCauchy (Data)
open TorusSpacetime (Field)
open TorusCauchyLimit (coupling)
open TorusParseval (Torus)
open TorusADM (Shift)

def Evolution (B : ℝ) (D : Data) (T : Slab) (X : Field) :=
  ∃ (I : Set ℝ) (N : ℝ → Torus → ℝ) (β : ℝ → Torus → Shift),
    IsOpen I ∧ T.closed ⊆ I ∧ TorusPointwise.Smooth I X ∧
    TorusRecovery.SplitField T.closed X N β ∧ TorusInitialSlice.Starts D X ∧
    ∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t

variable {g : ℝ} {n : ℕ} (hg : g ≠ 0) (h : 6 ≤ 2*n) (D : Data)

def decoded : Field :=
  letI := TorusSpinAxes.setup hg
  let B := coupling g
  let L := TorusDynamical.device (2*n) (TorusConcrete.model B h)
  let init := fun m => TorusEmbedding.project (2*n) m (TorusPreparation.initial B h D)
  TorusDecoded.field h L init

theorem readout (T : Slab) (adm : TorusCanonical.constraints (coupling g) D)
    (existsSmooth : ∃ X, Evolution (coupling g) D T X) :
    (∀ X, Evolution (coupling g) D T X → EqOn (decoded hg h D) X T.closed) ∧
    (T.lo < T.hi → ∀ t, t ∈ T.closed → TorusRestricted.Laws T (g^2) (decoded hg h D) t) := by
  let inst := TorusSpinAxes.setup hg
  obtain ⟨_,_,_,_,run⟩ := TorusTheorem.realization hg n h
  have agree (X : Field) (s : Evolution (coupling g) D T X) :
      EqOn (decoded hg h D) X T.closed ∧
      (T.lo < T.hi → ∀ t, t ∈ T.closed → TorusRestricted.Laws T (g^2) (decoded hg h D) t) := by
    obtain ⟨I,N,β,i,j,u,a,r,e⟩ := s
    obtain ⟨_,_,_,_,_,_,o,_⟩ := run D adm X I T N β i j u a r e
    exact ⟨o.1,o.2.2⟩
  obtain ⟨X,s⟩ := existsSmooth
  exact ⟨fun Y y => (agree Y y).1,(agree X s).2⟩

end Gravity.TorusFromData
