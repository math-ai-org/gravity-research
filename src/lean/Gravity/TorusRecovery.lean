module
public import Gravity.TorusIdentification

/-! Recover the spacetime metric from periodic scalar probes on the
same devices as the dynamical limit. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusRecovery
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusParseval TorusChain TorusMaterial TorusADM TorusHamiltonian
open TorusScalarEnergy TorusPivot TorusPulse TorusLimit Filter
open scoped Matrix

variable {s : ℕ} (hs : 3 ≤ s) {x : Phase} {N : Torus → ℝ} {β : Torus → Shift}

def chart (a : ADM hs x N β) : Chart where
  e z := TorusTetrad.localFrame (position hs x.fst z)
  basis := continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun z =>
    ((TorusTetrad.regular (TorusADM.chart (a z))).2.basis i j).continuousAt.comp
      (position hs x.fst).continuous.continuousAt
  coframe := continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun z =>
    ((TorusTetrad.regular (TorusADM.chart (a z))).2.inverse i j).continuousAt.comp
      (position hs x.fst).continuous.continuousAt
  timelike z := (TorusOrthogonal.frameLaw (TorusADM.chart (a z)) (TorusTetrad.symmetry _)).2

theorem volume (a : ADM hs x N β) :
    Continuous (fun z => N z * Real.sqrt (space (metric hs x z)).det) := by
  have c : Continuous (fun z => |(TorusTetrad.localFrame (position hs x.fst z)).R.det|) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (TorusSmoothDensity.volume (TorusTetrad.regular (TorusADM.chart (a z))).2).continuousAt.comp
      (position hs x.fst).continuous.continuousAt
  exact c.congr fun z => TorusADM.volume (a z) (TorusTetrad.symmetry _)

theorem regular (a : ADM hs x N β) :
    TorusPolarization.Regular (coefficients hs x N β) := by
  let F := chart hs a
  have c : Continuous N := (lapseField F).continuous.congr fun z =>
    TorusADM.lapse (a z) (TorusTetrad.symmetry _)
  have v := volume hs a
  have r : Continuous (fun z => Real.sqrt (space (metric hs x z)).det) := by
    apply (v.div c (fun z => (a z).lapse.ne')).congr
    intro z
    exact mul_div_cancel_left₀ _ (a z).lapse.ne'
  have e (i j : Fin 3) (z : Torus) :
      (coefficients hs x N β z).D i j =
        (N z * Real.sqrt (space (metric hs x z)).det) * spatialField F i j z :=
    congrArg (_ * ·) (TorusADM.spatial (a z) (TorusTetrad.symmetry _) i j).symm
  refine ⟨c.div r (fun z => (Real.sqrt_pos.mpr (a z).positive.det_pos).ne'),?_,?_,?_⟩
  · intro i
    exact (shiftField F i).continuous.congr fun z => TorusADM.shift (a z) (TorusTetrad.symmetry _) i
  · exact fun i j => (v.mul (spatialField F i j).continuous).congr fun z => (e i j z).symm
  · intro z i j
    rw [e,e,spatialSym F i j]

theorem reconstruct {G : TorusCoordinates.Mat} {n : ℝ} {b : Shift} (a : Split G n b)
    {c : Coeff} (e : c = fromADM G n b) :
    n^4 = c.A * c.D.det ∧ n / c.A = Real.sqrt (space G).det ∧
      (n * (n/c.A)) • c.D⁻¹ = space G := by
  let r := Real.sqrt (space G).det
  have h : 0 < r := Real.sqrt_pos.mpr a.positive.det_pos
  have d : (space G).det = r^2 := (Real.sq_sqrt a.positive.det_pos.le).symm
  have t : c.A = n/r := by rw [e]; rfl
  have u : c.D = (n*r) • (space G)⁻¹ := by rw [e]; rfl
  have f : n^4 = c.A * c.D.det := by
    rw [u,t,ScalarProbe.determinant n r (space G) h d]
    field_simp
  obtain ⟨_,y,z⟩ := ScalarProbe.reconstruct n r c.A n (space G) c.D a.lapse h d t u a.lapse f
  exact ⟨f,y,by rw [y]; exact z⟩


theorem determine {G H : TorusCoordinates.Mat} {n m : ℝ} {b c : Shift}
    (a : Split G n b) (d : Split H m c) (u : Symmetric G) (v : Symmetric H)
    (e : fromADM G n b = fromADM H m c) : G = H := by
  obtain ⟨x,_,z⟩ := reconstruct a rfl
  obtain ⟨y,_,w⟩ := reconstruct d e
  have en : n = m := (pow_left_inj₀ a.lapse.le d.lapse.le (by decide : 4 ≠ 0)).mp (x.trans y.symm)
  have eb : b = c := congrArg Coeff.shift e
  subst m c
  have eq : space G = space H := z.symm.trans w
  have col (i) : G (Fin.succ i) 0 = H (Fin.succ i) 0 := by rw [a.shift,d.shift,eq]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [a.time,d.time,eq]
  · rw [u 0,v 0,col]
  · exact col _
  · rename_i k l
    exact congrArg (fun M : Spatial => M k l) eq

variable {C : TorusLegendre.Coefficients} {D : ∀ m, Apparatus s C m}
  {Z : ∀ m, ℝ → Modes m} {t : ℝ}

theorem identify {y : Phase} {M : Torus → ℝ} {γ : Torus → Shift}
    (a : ADM hs x N β) (b : ADM hs y M γ)
    (p : Matches D Z t (coefficients hs x N β)) (q : Matches D Z t (coefficients hs y M γ)) :
    metric hs x = metric hs y := by
  let _ := PulseLimit.proper
  have e := TorusIdentification.coefficients (regular hs a) (regular hs b)
    (fun u v hu hv => tendsto_nhds_unique (p u v hu hv 1 one_ne_zero)
      (q u v hu hv 1 one_ne_zero))
  exact funext fun z => determine (a z) (b z) (TorusTetrad.symmetry _) (TorusTetrad.symmetry _)
    (congrFun e z)

open TorusDynamical
open TorusCoefficients (order)
open Set

def spacetime (X : TorusSpacetime.Field) (t : ℝ) (z : Torus) := TorusLocal.metric (X t z)

def SplitField (I : Set ℝ) (X : TorusSpacetime.Field) (N : ℝ → Torus → ℝ)
    (β : ℝ → Torus → Shift) :=
  ∀ r ∈ I, ∀ z, Split (spacetime X r z) (N r z) (β r z)

def Measured (D : ∀ m, Apparatus s C m) (Z : ∀ m, ℝ → Modes m) (t : ℝ)
    (X : TorusSpacetime.Field) (N : Torus → ℝ) (β : Torus → Shift) :=
  Matches D Z t (fun z => fromADM (spacetime X t z) (N z) (β z)) ∧
  ∀ (y : Phase) (M : Torus → ℝ) (γ : Torus → Shift), ADM hs y M γ →
    Matches D Z t (coefficients hs y M γ) → metric hs y = spacetime X t

theorem read {I : Set ℝ} {X : TorusSpacetime.Field} {T : Slab} {B : ℝ}
    (h : 6 ≤ s) (nz : B ≠ 0) (smooth : TorusSpacetime.Smooth I X)
    {D : ∀ m, Apparatus s (TorusConcrete.model B h) m}
    (result : Result s (TorusConcrete.model B h) B (TorusConcrete.atlas h nz)
      D (lift B h X) Z T) (ht : t ∈ T.closed) (hi : t ∈ I)
    (adm : ∀ z, Split (spacetime X t z) (N z) (β z)) :
    Measured (order h) D Z t X N β := by
  have e : metric (order h) (lift B h X t) = spacetime X t := by
    funext z
    change TorusLocal.metric (position (order h) (TorusSpacetime.state s X t) z) = _
    rw [TorusSpacetime.original _ smooth hi]
    rfl
  have a : ADM (order h) (lift B h X t) N β := by
    intro z
    rw [e]
    exact adm z
  have m := TorusPulse.measured h nz result ht a
  constructor
  · have hc : coefficients (order h) (lift B h X t) N β =
        fun z => fromADM (spacetime X t z) (N z) (β z) := by
      funext z
      rw [TorusHamiltonian.coefficients,e]
    rw [hc] at m
    exact m
  · exact fun _ _ _ b q => (identify (order h) b a q m).trans e

/-- The same finite devices give both dynamical limits and the
ten metric components inferred from scalar energy differences. -/
theorem realization {B : ℝ} (n : ℕ) (h : 6 ≤ 2*n) (nz : B ≠ 0) :
    let C := TorusConcrete.model B h
    let D := device (2*n) C
    (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (X : TorusSpacetime.Field) (I : Set ℝ) (T : Slab)
      (N : ℝ → Torus → ℝ) (β : ℝ → Torus → Shift),
    IsOpen I → T.closed ⊆ I →
    TorusSpacetime.Smooth I X → SplitField I X N β →
    (∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t) →
    ∃ Z : ∀ m, ℝ → Modes m, Result (2*n) C B (TorusConcrete.atlas h nz)
      D (lift B h X) Z T ∧
      ∀ t, t ∈ T.closed → Measured (order h) D Z t X (N t) (β t) := by
  obtain ⟨obs,logical,dyn⟩ := TorusDynamical.realization n h nz
  refine ⟨obs,logical,?_⟩
  intro X I T N β hI J smooth adm eq
  obtain ⟨Z,res⟩ := dyn X I T hI J smooth
    (fun r hr z => TorusADM.chart (adm r hr z)) eq
  exact ⟨Z,res,fun t ht => read h nz smooth res ht (J ht)
    (adm t (J ht))⟩
end Gravity.TorusRecovery
