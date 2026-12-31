module
public import Gravity.TorusRecovery

/-! Variation of the scalar in the same eleven-field density.
The flux is a contravariant vector density in the torus coordinates. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCurrent
open TorusFrame TorusLocal TorusPointHessian TorusADM TorusTetrad TorusBlocks
open TorusDisplacement TorusWave TorusSpacetime TorusParseval TorusFirstVariation
open TorusCoordinates (Mat)
open HarmonicJets (Vec)
open scoped ContDiff Topology Matrix

def column : Fin 4 → Column := Fin.cases none some

def slot (i : Fin 4) := index (column i)

theorem numberColumn (i : Fin 4) : number (column i) = i := by
  cases i using Fin.cases <;> rfl

def gradient (x : Point) : Vec := fun j => x (slot j) 10

def current (G : Mat) (w : Vec) : Vec := Real.sqrt (-G.det) • (G⁻¹ *ᵥ w)

theorem raised {G : Mat} {n : ℝ} {b : Shift} (a : Split G n b)
    (s : TorusPivot.Symmetric G) (x : Point) (i : Fin 4) :
    HarmonicCone.gram (TorusADM.cov G i) (differential (TorusOrthogonal.tetrad G) x).2 =
      (G⁻¹ *ᵥ gradient x) i := by
  let e := TorusOrthogonal.tetrad G
  have u : (differential e x).2 =
      TorusScalarEnergy.pull G (fun j => x (d j) 10) + x none 10 • TorusADM.cov G 0 := by
    rw [TorusPointHessian.value,Prod.snd_add]
    congr 1
    · exact scalarDerivative G (fun j => x (d j))
    · funext k
      exact mul_comm (e.E k 0) (x none 10)
  rw [u,TorusMatter.add,TorusMatter.scale,TorusScalarEnergy.pull,TorusScalarEnergy.rightSum,
    TorusADM.gram a s,Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n := 3),add_comm]
  congr 1
  · exact mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ => by rw [TorusADM.gram a s]; exact mul_comm _ _

variable {x : Point} {n : ℝ} {b : Shift} (B : ℝ)

theorem flux (a : Split (TorusLocal.metric (x (some none))) n b) (i : Fin 4) :
    fderiv ℝ (integrand B localFrame) x (put (slot i) (scalar 1)) =
    -current (TorusLocal.metric (x (some none))) (gradient x) i := by
  let G := TorusLocal.metric (x (some none))
  let e := localFrame (x (some none))
  have h : DifferentiableAt ℝ (integrand B localFrame) x :=
    (TorusSmoothDensity.density B (TorusTetrad.regular (TorusADM.chart a)).2).differentiableAt (by simp)
  have z : put (slot i) (scalar 1) (some none) = 0 := by
    change (Pi.single (index (column i)) (scalar 1) : Point) (some none) = 0
    cases column i <;> simp [index,d]
  rw [first h z]
  have g : TorusPointHessian.cov e (column i) = TorusADM.cov G i := by
    funext k; rw [TorusPointHessian.cov,numberColumn]; rfl
  change crossTerm B e x (Pi.single (index (column i)) (scalar 1)) = _
  simp only [crossTerm,TorusPointHessian.single,TorusDisplacement.forward,g]
  have m := congrArg Prod.snd (TorusMatter.offsetValue B |e.R.det| (TorusADM.cov G i)
    (differential e x))
  refine m.trans ?_
  have sym := TorusTetrad.symmetry (x (some none))
  have v : Real.sqrt (-G.det) = |e.R.det| :=
    TorusCoordinates.volumeLaw _ (TorusOrthogonal.frameLaw (TorusADM.domain a sym) sym).1
  change -|e.R.det| * HarmonicCone.gram _ _ = -((Real.sqrt (-G.det)) * (G⁻¹ *ᵥ gradient x) i)
  have r : HarmonicCone.gram (TorusADM.cov G i) (differential e x).2 =
      (G⁻¹ *ᵥ gradient x) i := raised a sym x i
  rw [r,v,neg_mul]


theorem constant (x : Point) (r : ℝ) :
    integrand B localFrame (x + r • put (some none) (scalar 1)) = integrand B localFrame x := by
  have u : r • scalar 1 = scalar r := by
    unfold scalar
    rw [← Pi.single_smul',smul_eq_mul,mul_one]
  change integrand B localFrame (x + r • (Pi.single (some none) (scalar 1) : Point)) = _
  simp [integrand,TorusLocal.density,localFrame,u,TorusDisplacement.metric,d]

theorem source (a : Split (TorusLocal.metric (x (some none))) n b) :
    fderiv ℝ (integrand B localFrame) x (put (some none) (scalar 1)) = 0 := by
  let v := put (some none) (scalar 1)
  have h : DifferentiableAt ℝ (integrand B localFrame) x :=
    (TorusSmoothDensity.density B (TorusTetrad.regular (TorusADM.chart a)).2).differentiableAt (by simp)
  have l : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have p := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
  exact p.unique ((hasDerivAt_const (0:ℝ) (integrand B localFrame x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (constant B x)))

open TorusRecovery TorusGenerator Set Filter

def fluxField (X : TorusSpacetime.Field) (t : ℝ) (z : Torus) :=
  current (spacetime X t z) (gradient (jet X t z))

def divergence (J : ℝ → Torus → Vec) (t : ℝ) (z : Torus) : ℝ :=
  deriv (fun r => J r z 0) t + ∑ i : Axis,
    deriv (fun r : ℝ => J t (z + TorusShift.displacement (r • axis i)) i.succ) 0

def wave (X : TorusSpacetime.Field) (t : ℝ) :=
  ∀ z, divergence (fluxField X) t z = 0

variable {I : Set ℝ} {X : TorusSpacetime.Field} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → Shift} {t : ℝ}

theorem value (a : SplitField I X N β) (ht : t ∈ I) (z : Torus) (i : Fin 4) :
    localForm B X t z (put (slot i) (scalar 1)) = -fluxField X t z i :=
  flux B (x := jet X t z) (a t ht z) i

theorem equation (hi : IsOpen I) (a : SplitField I X N β) (ht : t ∈ I)
    (law : TorusFirstVariation.equation B X t) : wave X t := by
  intro z
  have u := law z (scalar 1)
  have zero : localForm B X t z (put (some none) (scalar 1)) = 0 :=
    source B (x := jet X t z) (a t ht z)
  have dt : (fun r => localForm B X r z (put none (scalar 1))) =ᶠ[𝓝 t]
      fun r => -fluxField X r z 0 := by
    filter_upwards [hi.mem_nhds ht] with r hr
    exact value B a hr z 0
  have ds (i : Axis) (y : Torus) :
      localForm B X t y (put (d i) (scalar 1)) = -fluxField X t y i.succ :=
    value B a ht y i.succ
  rw [zero,dt.deriv_eq] at u
  simp only [ds,deriv.fun_neg,Finset.sum_neg_distrib,← neg_add,neg_eq_zero] at u
  exact u
end Gravity.TorusCurrent
