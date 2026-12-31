module
public import Gravity.TorusScalarEnergy

/-! A scalar pulse leaves every metric pair fixed, including the
momenta of the lapse and shift. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusDisplacement
open TorusCoordinates TorusFrame TorusADM TorusPivot TorusScalarEnergy
open HarmonicJets HarmonicDensity
open TorusOrthogonal (tetrad)
open scoped Matrix

def scalar (b : ℝ) : Components := Pi.single 10 b

theorem rawScalar (b : ℝ) : raw (scalar b) = (0,b) := by
  apply Prod.ext
  · funext i j
    change scalar b (TorusCoordinates.order i j) / TorusCoordinates.scale i j = 0
    have h : TorusCoordinates.order i j ≠ 10 := by fin_cases i <;> fin_cases j <;> decide
    simp [scalar,h]
  · change scalar b 10 = b
    simp [scalar]

theorem metric (x : Components) (b : ℝ) :
    TorusLocal.metric (x + scalar b) = TorusLocal.metric x := by
  simp [TorusLocal.metric,map_add,rawScalar]

theorem forward (e : Tetrad) (b : ℝ) :
    (frame e).forward (scalar b) = (0,b) := by
  change transform e.E (raw (scalar b)) = _
  rw [rawScalar]
  apply Prod.ext
  · change entries (e.E * Matrix.of (0 : Two) * e.Eᵀ) = 0
    simp
    rfl
  · rfl

theorem dualScalar (e : Tetrad) (b : ℝ) : covector (frame e) (scalar b) = (0,b) := by
  refine TorusCovectors.separate e ?_ (fun _ _ => rfl) ?_
  · exact representSym _
  intro w
  rw [TorusFrame.dual]
  change _ = HarmonicSymbol.contraction 0 _ + b * w 10
  simp [scalar,Pi.single_apply,HarmonicSymbol.contraction]

theorem scalarRead (e : Tetrad) (p : Components) : (covector (frame e) p).2 = p 10 := by
  have h := TorusFrame.dual (frame e) p (scalar 1)
  rw [forward] at h
  simpa [HarmonicSymbol.dual,HarmonicSymbol.contraction,scalar,Pi.single_apply] using h

def derivatives (e : Tetrad) (x : Fin 3 → Components) :=
  ∑ i, direction (fun a => e.E a i.succ) ((frame e).forward (x i))

theorem scalarDerivative (G : Mat) (x : Fin 3 → Components) :
    (derivatives (tetrad G) x).2 = pull G (fun i => x i 10) := by
  rw [derivatives,Prod.snd_sum,pull]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext j
  exact mul_comm ((tetrad G).E j i.succ) (x i 10)

theorem unchanged (e : Tetrad) (x : Fin 3 → Components) (k : Shift) :
    (derivatives e (fun i => x i + scalar (k i))).1 = (derivatives e x).1 := by
  simp only [derivatives,map_add,forward,Finset.sum_add_distrib,Prod.fst_add]
  have h (i : Fin 3) : (direction (fun a => e.E a i.succ) (0,k i)).1 = 0 := by
    funext a b c
    change e.E a i.succ * (0 : Two) b c = 0
    simp
  simp [Prod.fst_sum,h]

def localEnergy (B : ℝ) (G : Mat) (x : Fin 3 → Components) (p : Components) :=
  let e := tetrad G
  TorusMatter.energy B |e.R.det| (time e) (derivatives e x) (covector (frame e) p)

def fixed (B : ℝ) (G : Mat) (x : Fin 3 → Components) (p : Components) :=
  let e := tetrad G
  TorusMatter.gravity B |e.R.det| (time e) (derivatives e x).1 (covector (frame e) p).1

variable {G : Mat} {N : ℝ} {β : Shift}

theorem split (B : ℝ) (a : Split G N β) (s : Symmetric G)
    (x : Fin 3 → Components) (p : Components) :
    localEnergy B G x p = fixed B G x p +
      response (fromADM G N β) (p 10) (fun i => x i 10) / 2 := by
  have t := (TorusOrthogonal.frameLaw (domain a s) s).2
  dsimp only [localEnergy,fixed]
  rw [TorusMatter.split _ _ _ _ _ (TorusCoordinates.volume _) t,scalarRead,scalarDerivative]
  exact congrArg (_ + ·) (TorusScalarEnergy.value a s _ _)


def displaced (x : Fin 3 → Components) (k : Shift) (r : ℝ) :=
  fun i => x i + scalar (r * k i)

theorem move (B : ℝ) (a : Split G N β) (s : Symmetric G)
    (x : Fin 3 → Components) (p : Components) (b r : ℝ) (k : Shift) :
    localEnergy B G (displaced x k r) (p + scalar (r*b)) =
      fixed B G x p + response (fromADM G N β)
        (p 10 + r*b) ((fun i => x i 10) + r • k) / 2 := by
  rw [split B a s]
  have e : fixed B G (displaced x k r) (p + scalar (r*b)) = fixed B G x p := by
    unfold displaced
    dsimp only [fixed]
    rw [TorusFrame.add,dualScalar,Prod.fst_add,add_zero,unchanged _ x (fun i => r * k i)]
  have f : (fun i => displaced x k r i 10) = (fun i => x i 10) + r • k := by
    funext i
    simp [scalar,displaced]
  rw [e,f,Pi.add_apply]
  simp [scalar]

theorem central (B : ℝ) (a : Split G N β) (s : Symmetric G)
    (x : Fin 3 → Components) (p : Components) (b r : ℝ) (k : Shift) :
    localEnergy B G (displaced x k r) (p + scalar (r*b)) +
    localEnergy B G (displaced x k (-r)) (p + scalar ((-r)*b)) -
    2 * localEnergy B G x p = r^2 * response (fromADM G N β) b k := by
  rw [move B a s,move B a s,split B a s]
  linear_combination TorusScalarEnergy.central (fromADM G N β) (p 10) b r (fun i => x i 10) k
end Gravity.TorusDisplacement
