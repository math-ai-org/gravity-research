module
public import Gravity.TorusFromData
public import Mathlib.Algebra.Order.Star.Real

/-! A non-vacuity check on arbitrary time intervals. The zero
field denotes the flat metric and a zero scalar in the chosen coordinates. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusVacuum
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusCauchy TorusFromData TorusInduced TorusGauss TorusCanonical
open TorusParseval (Torus)
open TorusCoordinates (Mat)
open TorusADM (Spatial)
open TorusSpacetime (Field)
open scoped Matrix Matrix.Norms.Operator

def data : Data where
  q _ := 1
  k _ := 0
  φ _ := 0
  π _ := 0
  N _ := 1
  β _ := 0
  positive _ := Matrix.PosDef.one
  lapse _ := one_pos
  symmetric _ _ _ := rfl

theorem spatial (i : Fin 3) (z : Torus) : intrinsic data i z = 0 := by
  have e : Matrix.of (firstKind data z i) = (0 : Spatial) := by
    ext j k
    simp [firstKind,dx,data]
  rw [intrinsic,e,mul_zero]

theorem adm (B : ℝ) : TorusCanonical.constraints B data := by
  have p (z : Torus) : lowered B data z = 0 := by simp [lower,shape,data]
  have d (z : Torus) (i : Fin 3) : derivative data z i (lowered B data) = 0 := by
    simp [TorusCanonical.derivative,p,dx]
  have r (z : Torus) : TorusGaussTrace.scalar data z = 0 := by
    simp [TorusGaussTrace.scalar,riemann,localTerm,spatial,dx]
  have v (z : Torus) : TorusSliceMatter.grad data z = 0 := by
    ext i
    simp [TorusSliceMatter.grad,data,dx]
  intro z
  simp only [H,Hi,d,p,r,TorusSliceMatter.norm,v]
  simp [data]

theorem flat (z : Torus) : metric data z = TorusBasis.flat := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [metric,data,block,TorusBasis.flat,HarmonicJets.η,HarmonicJets.sign,Matrix.one_apply,eq_comm (a := (0 : HarmonicJets.Index))]

theorem time (z : Torus) : first data z = 0 := by
  have v : velocity data z = 0 := by
    ext i j
    simp [velocity,lie,data,dx]
  have e : trial data z = 0 := by
    funext i
    cases i using Fin.cases
    · ext j k
      cases j using Fin.cases <;> cases k using Fin.cases <;> simp [trial,v,block]
    · simp [trial,dx,flat]
  have k (i : HarmonicJets.Index) : TorusConnection.lower 0 i = 0 := by
    ext j l
    simp [TorusConnection.lower]
  rw [first,e,TorusGaugeData.complete,zero_add]
  funext i
  by_cases b : i = 0
  · ext j l
    simp [TorusGaugeData.adjust,b,TorusGaugeData.row,TorusGaugeData.solve,TorusGaugeData.clock,k]
  simp [TorusGaugeData.adjust,b]

theorem starts : TorusInitialSlice.Starts data 0 := by
  intro z
  have g : gradient data z 0 = 0 := by simp [gradient,data,dx]
  constructor
  · rw [position,flat,sub_self]
    exact (map_zero TorusCoordinates.pack).symm
  rw [speed,time,g]
  change fderiv ℝ (fun _ : TorusRegularPath.SpaceTime => (0 : TorusFrame.Components))
    _ _ = TorusCoordinates.pack 0
  simp


open TorusLocal (integrand Point)
open TorusBlocks (put)
open TorusTetrad (localFrame)
open TorusFrame (Components)

theorem constant (B : ℝ) (v : Components) (r : ℝ) :
    integrand B localFrame (r • put (some none) v) = 0 := by
  change integrand B localFrame (r • (Pi.single (some none) v : Point)) = 0
  simp [integrand,TorusLocal.density,TorusWave.d,HarmonicDensity.density]

theorem source (B : ℝ) (v : Components) :
    fderiv ℝ (integrand B localFrame) 0 (put (some none) v) = 0 := by
  let w := put (some none) v
  have h : DifferentiableAt ℝ (integrand B localFrame) 0 :=
    (TorusSmoothDensity.density B (TorusTetrad.regular TorusTetrad.flat).2).differentiableAt (by simp)
  have l : HasDerivAt (fun r : ℝ => r • w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have e := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
  exact e.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (constant B v)))

theorem jet (t : ℝ) (z : Torus) : TorusSpacetime.jet 0 t z = 0 := by
  have u : TorusSpacetime.shifted 0 = fun _ => 0 := rfl
  funext a
  rcases a with (_|_|i) <;> simp [TorusSpacetime.jet,u]

theorem equation (B t : ℝ) : TorusFirstVariation.equation B 0 t := by
  intro z v
  simp [TorusFirstVariation.localForm,jet,source]

theorem evolution (B : ℝ) (T : Slab) : Evolution B data T 0 := by
  refine ⟨univ,fun _ => data.N,fun _ => data.β,isOpen_univ,subset_univ _,
    fun _ _ _ => contDiffAt_const,?_,starts,fun t _ => equation B t⟩
  intro t _ z
  have m := split data z
  have e : TorusRecovery.spacetime 0 t z = TorusBasis.flat := by
    ext i j
    simp [TorusRecovery.spacetime,TorusLocal.metric,TorusBasis.flat]
  rwa [e,← flat z]

theorem realization {g : ℝ} {n : ℕ} (hg : g ≠ 0) (h : 6 ≤ 2*n) (T : Slab) :
    EqOn (decoded hg h data) 0 T.closed ∧
    (T.lo < T.hi → ∀ t, t ∈ T.closed → TorusRestricted.Laws T (g^2) (decoded hg h data) t) := by
  have v := evolution (TorusCauchyLimit.coupling g) T
  obtain ⟨p,q⟩ := readout hg h data T (adm _) ⟨0,v⟩
  exact ⟨p 0 v,q⟩
end Gravity.TorusVacuum
