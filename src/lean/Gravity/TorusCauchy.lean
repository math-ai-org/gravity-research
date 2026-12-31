module
public import Gravity.TorusGaugeData

/-! Cauchy data in the variables of the realization theorem.
The scalar momentum is the density r times its normal derivative.
The time row is solved after fixing the six spatial velocities. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCauchy
open TorusParseval (Torus)
open TorusCoordinates (Mat)
open TorusADM (Spatial Shift)
open TorusFrame (Components)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator
open scoped Matrix

structure Data where
  q : Torus → Spatial
  k : Torus → Spatial
  φ : Torus → ℝ
  π : Torus → ℝ
  N : Torus → ℝ
  β : Torus → Shift
  positive : ∀ z, (q z).PosDef
  lapse : ∀ z, 0 < N z
  symmetric : ∀ z i j, k z i j = k z j i

def dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 3)
    (f : Torus → E) (z : Torus) :=
  deriv (fun r : ℝ => f (z + TorusShift.displacement (r • TorusGenerator.axis i))) 0

def block (a : ℝ) (v : Shift) (q : Spatial) : Mat :=
  Matrix.of (Fin.cons (Fin.cons a v) (fun i => Fin.cons (v i) (q i)))

variable (D : Data)
def metric (z : Torus) :=
  block (-(D.N z)^2 + D.β z ⬝ᵥ D.q z *ᵥ D.β z) (D.q z *ᵥ D.β z) (D.q z)

def lie (z : Torus) (i j : Fin 3) :=
  ∑ a, (D.β z a * dx a (fun y => D.q y i j) z +
        D.q z a j * dx i (fun y => D.β y a) z + D.q z i a * dx j (fun y => D.β y a) z)

def velocity (z : Torus) : Spatial :=
  Matrix.of fun i j => 2 * D.N z * D.k z i j + lie D z i j

def trial (z : Torus) : TorusConnection.Tensor :=
  Fin.cons (block 0 0 (velocity D z)) (fun i => dx i (metric D) z)

def first (z : Torus) := TorusGaugeData.complete (metric D z)⁻¹ (trial D z)

def gradient (z : Torus) : Vec :=
  let d := fun i => dx i D.φ z
  Fin.cons (D.N z * D.π z / Real.sqrt (D.q z).det + D.β z ⬝ᵥ d) d

def connection (i : Fin 3) (z : Torus) :=
  TorusConnection.gamma (metric D z) (first D z) i.succ

def curvature (z : Torus) : TorusSpatialConstraint.SpatialCurvature :=
  fun i j => dx i (connection D j) z - dx j (connection D i) z +
    connection D i z * connection D j z - connection D j z * connection D i z

def constraints (κ : ℝ) := ∀ z, TorusSpatialConstraint.constraints κ (metric D z)⁻¹
    (curvature D z) (gradient D z)

def position (z : Torus) : Components :=
  TorusCoordinates.pack (TorusCoordinates.entries (metric D z - TorusBasis.flat),D.φ z)

def speed (z : Torus) : Components :=
  TorusCoordinates.pack (TorusCoordinates.entries (first D z 0),gradient D z 0)

theorem qSym (z : Torus) (i j : Fin 3) : D.q z i j = D.q z j i := by
  simpa using (D.positive z).isHermitian.apply j i

theorem blockSym {q : Spatial} (a : ℝ) (v : Shift) (s : ∀ i j, q i j = q j i) :
    TorusPivot.Symmetric (block a v q) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block,s]

theorem symmetry (z : Torus) : TorusPivot.Symmetric (metric D z) :=
  blockSym _ _ (qSym D z)

theorem split (z : Torus) : TorusADM.Split (metric D z) (D.N z) (D.β z) :=
  ⟨D.lapse z,D.positive z,fun _ => rfl,rfl⟩

theorem velocitySym (z : Torus) (i j : Fin 3) : velocity D z i j = velocity D z j i := by
  have e : (fun y => D.q y i j) = fun y => D.q y j i := funext fun y => qSym D y i j
  rw [velocity,Matrix.of_apply,Matrix.of_apply,D.symmetric z i j,lie,lie,e]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [qSym D z a j,qSym D z i a]
  ring

theorem speedSym (z : Torus) : TorusPivot.Symmetric (first D z 0) := by
  intro i j
  simp only [first,TorusGaugeData.complete,Pi.add_apply,Matrix.add_apply]
  rw [TorusGaugeData.symmetric _ 0 i j]
  exact congrArg (· + _) (blockSym 0 0 (velocitySym D z) i j)

theorem fixed (z : Torus) (i j : Fin 3) :
    first D z 0 i.succ j.succ = 2 * D.N z * D.k z i j + lie D z i j :=
  TorusGaugeData.fixed _ _ i j

theorem harmonic (z : Torus) : TorusGaugeData.clock (metric D z)⁻¹ (first D z) = 0 := by
  apply TorusGaugeData.harmonic
  rw [TorusADM.inverseTime (split D z) (symmetry D z),TorusADM.normal,Fin.cons_zero]
  exact div_ne_zero (by norm_num) (pow_ne_zero _ (D.lapse z).ne')

end Gravity.TorusCauchy
