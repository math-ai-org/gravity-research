module
public import Gravity.TorusFrameDensity

/-! The pointwise Hamiltonian uses a metric-dependent tetrad. The
coordinate formula below holds throughout its open chart. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusJetDensity
open HarmonicJets (Index Vec)
open TorusCoordinates (Mat Tetrad raw frame)
open TorusFrame TorusLocal TorusTetrad TorusPointHessian TorusFrameDensity
open TorusCurrent TorusDensitized TorusConnection TorusPalatini
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def unpack : Components →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun x => Matrix.of (raw x).1
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun a x => by rw [map_smul]; rfl }

def base (x : Point) := metric (x (some none))
def tangent (x : Point) (i : Index) := unpack (x (slot i))
def metricDensity (x : Point) := H (base x)
def rate (x : Point) := change (base x) (tangent x)
def connection (x : Point) := gamma (base x) (tangent x)
def gauge (x : Point) := clock (metricDensity x) (rate x)
def good (x : Point) := chart (x (some none))

theorem sym (x : Point) : Sym (tangent x) := fun i => TorusCoordinates.sym (x (slot i))

theorem field (e : Tetrad) (x : Point) :
    (differential e x).2 = e.E *ᵥ gradient x := by
  rw [TorusPointHessian.value,Prod.snd_add,Prod.snd_sum]
  funext i
  rw [Pi.add_apply,Finset.sum_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n := 3),add_comm]
  rfl

theorem tensor (e : Tetrad) (x : Point) :
    derivatives (differential e x) = TorusBasis.pull e (tangent x) := by
  funext i
  ext j k
  rw [derivatives,TorusPointHessian.value,Prod.fst_add,Prod.fst_sum,Matrix.of_apply,
    Pi.add_apply,Pi.add_apply,Pi.add_apply,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply]
  rw [TorusBasis.pull,TorusBasis.mix,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply,
    Fin.sum_univ_succ (n := 3),add_comm]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  rfl

variable {x : Point}

theorem regular (d : good x) : (base x).det < 0 := by
  let e := localFrame (x (some none))
  have u : TorusCoordinates.Orthonormal e (base x) :=
    (TorusOrthogonal.frameLaw d (TorusTetrad.symmetry _)).1
  rw [TorusCoordinates.determinant e u]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (abs_pos.mp (TorusCoordinates.volume e)))

theorem value (B : ℝ) (d : good x) :
    integrand B localFrame x = coordinate B (vol (base x)) (base x) (base x)⁻¹
      (connection x) (gradient x) := by
  let e := localFrame (x (some none))
  have u : TorusCoordinates.Orthonormal e (base x) :=
    (TorusOrthogonal.frameLaw d (TorusTetrad.symmetry _)).1
  have t := basis u (TorusTetrad.symmetry _) (sym x) B _ _ (tensor e x) (field e x)
  rw [TorusPointHessian.value] at t
  exact t


theorem scaled (G : Mat) (C : Tensor) :
    quad (H G) C C = vol G * quad G⁻¹ C C := by
  simp only [quad,TorusPalatini.first,TorusPalatini.second,TorusPalatini.pair,H,Matrix.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum,mul_assoc]

theorem norm (d : good x) :
    let v := contracted (base x)⁻¹ (connection x)
    gauge x ⬝ᵥ metricDensity x *ᵥ gauge x = vol (base x) * (v ⬝ᵥ base x *ᵥ v) := by
  intro v
  have u : gauge x = base x *ᵥ v :=
    TorusConnection.gauge (regular d) (TorusTetrad.symmetry _) (sym x)
  rw [u,metricDensity,H,Matrix.smul_mulVec,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (unit (regular d)),Matrix.one_mulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_comm]

def lagrangian (B : ℝ) (x : Point) :=
  B * (quad (metricDensity x) (connection x) (connection x) -
    gauge x ⬝ᵥ metricDensity x *ᵥ gauge x / 2) -
      gradient x ⬝ᵥ metricDensity x *ᵥ gradient x / 2

theorem identify (B : ℝ) (d : good x) : integrand B localFrame x = lagrangian B x := by
  have q : gradient x ⬝ᵥ metricDensity x *ᵥ gradient x =
      vol (base x) * (gradient x ⬝ᵥ (base x)⁻¹ *ᵥ gradient x) := by
    rw [metricDensity,H,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [value B d,lagrangian,norm d,q,metricDensity,scaled,coordinate]
  dsimp only
  ring

theorem openGood (d : good x) : ∀ᶠ y in 𝓝 x, good y :=
  (continuousAt_apply (some none) x).eventually (TorusTetrad.regular d).1

def frozen (B : ℝ) (D : Tensor) (w : Vec) (x : Point) :=
  B * (connectionPart (metricDensity x) (rate x) D + gaugePart (metricDensity x) (rate x) w) -
      gradient x ⬝ᵥ metricDensity x *ᵥ gradient x / 2

def error (B : ℝ) (D : Tensor) (w : Vec) (x : Point) :=
  B * (quad (metricDensity x) (connection x - D) (connection x - D) -
    (gauge x - w) ⬝ᵥ metricDensity x *ᵥ (gauge x - w) / 2)

theorem split (B : ℝ) (d : good x) {D : Tensor} (t : TorsionFree D) (w : Vec) :
    integrand B localFrame x = frozen B D w x + error B D w x := by
  have p : quad (metricDensity x) (connection x) (connection x) =
      connectionPart (metricDensity x) (rate x) D +
        quad (metricDensity x) (connection x - D) (connection x - D) :=
    stationary (regular d) (TorusTetrad.symmetry _) (sym x) t
  have s : TorusPivot.Symmetric (base x) := TorusTetrad.symmetry _
  have q : -(gauge x ⬝ᵥ metricDensity x *ᵥ gauge x) / 2 =
      gaugePart (metricDensity x) (rate x) w -
      (gauge x-w) ⬝ᵥ metricDensity x *ᵥ (gauge x-w) / 2 :=
    stationaryGauge (unit ((det (regular d)).trans_lt (regular d))) (symH s) (rate x) w
  rw [identify B d,lagrangian,frozen,error,p]
  linear_combination B * q
end Gravity.TorusJetDensity
