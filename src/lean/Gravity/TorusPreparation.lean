module
public import Gravity.TorusInitialSlice

/-! The prepared finite product depends only on the Cauchy slice.
Inverse Fourier coordinates are unique on the regular data. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPreparation
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusScheme TorusLimit TorusDynamical TorusCauchy
open TorusInitialSlice TorusBianchi TorusContinuous TorusCoordinateField
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusFrame (Components)
open TorusCoefficients (order)
open SpinWave SpinFourier SpinRows SpinCopy SpinChart SpinContinuum
open Filter

variable {s : ℕ}
def read (hs : 3 ≤ s) (q : H) (z : Torus) := realize hs q z
def coefficients (hs : 3 ≤ s) := Function.invFun (read hs)

theorem injective (hs : 3 ≤ s) : Function.Injective (read hs) := by
  intro q u e
  apply TorusBessel.injective s
  apply TorusSynthesis.unique
  filter_upwards [readRealization hs q,readRealization hs u] with z b c
  exact b.symm.trans ((congrFun e z).trans c)

theorem unique (hs : 3 ≤ s) {q : H} {f : Torus → Components} (h : ∀ z, realize hs q z = f z) :
    coefficients hs f = q := by
  have e : read hs q = f := funext h
  rw [← e]
  exact Function.leftInverse_invFun (injective hs) q

def initial (B : ℝ) (hs : 6 ≤ s) (D : Data) : Phase :=
  let q := coefficients (show 3 ≤ s + 1 by omega) (position D)
  let v := coefficients (order hs) (speed D)
  WithLp.toLp 2 (q,TorusMomentumPath.momentum B hs q v)

theorem positionRead (hs : 3 ≤ s) (q : H) :
    realize (show 3 ≤ s+1 by omega) q = TorusChain.position hs q := by
  apply TorusContinuous.unique
  filter_upwards [represents (show 3 ≤ s+1 by omega) q,TorusChain.positionRead hs q]
    with z b c
  exact b.trans c.symm

theorem start {X : Field} {D : Data} {I : Set ℝ} (B : ℝ) (hs : 6 ≤ s) (r : Starts D X)
    (u : Region I X) (t : (0:ℝ) ∈ I) : initial B hs D = lift B hs X 0 := by
  let q := TorusSpacetime.state s X
  have a (z : Torus) : realize (show 3 ≤ s + 1 by omega) (q 0) z = position D z := by
    rw [positionRead (order hs),TorusSpacetime.original _ u.h t]
    exact (r z).1
  have b (z : Torus) : realize (order hs) (TorusSpacetime.speed q 0) z = speed D z := by
    have m := TorusSpacetime.first (order hs) u.h u.hi t (1,0)
    have h := temporal r u t z
    change fderiv ℝ (TorusSpacetime.shifted X) (0,0) (1,0) z = _ at h
    rw [m] at h
    exact h
  rw [initial,unique _ a,unique _ b]
  rfl

variable {C : TorusLegendre.Coefficients} {m : ℕ}

def prepared (B : ℝ) (hs : 6 ≤ s) (D : Data) (m : ℕ) :=
  row (chart m) (project s m (initial B hs D))

def discrepancy (B : ℝ) (hs : 6 ≤ s) (D : Data) (L : Apparatus s C m) (J : ℕ)
    (f : Modes m →L[ℝ] ℝ) (z t : ℝ) :=
  let ψ := state L.o (rows m) J L.f (prepared B hs D m) t
  ‖quantize (average L.o (rows m*J)) (L.test f) ψ - z • ψ‖

def CopyLimit (B : ℝ) (hs : 6 ≤ s) (D : Data) (L : ∀ m, Apparatus s C m)
    (Z : ∀ m, ℝ → Modes m) (T : Slab) :=
  ∀ᶠ m in atTop, ∀ f : Modes m →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
    ∀ t, t ∈ T.closed → discrepancy B hs D (L m) J f (f (Z m t)) t < ε

theorem copies {Z : ∀ m, ℝ → Modes m} {L : ∀ m, Apparatus s C m}
    {T : Slab} {D : Data} {B : ℝ} {hs : 6 ≤ s}
    (h : ∀ m, Z m 0 = project s m (initial B hs D)) (a : Fixed L Z T) :
    CopyLimit B hs D L Z T := by
  unfold Fixed SpinContinuum.discrepancy at a
  simp only [h] at a
  exact a

end Gravity.TorusPreparation
