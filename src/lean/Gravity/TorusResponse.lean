module
public import Gravity.TorusChain

/-! Smooth dependence of the coefficients on the Sobolev field. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusResponse
open TorusModes TorusFrame TorusGradient TorusContinuous TorusParseval
open TorusEncoding TorusChain TorusComposition MeasureTheory
open TorusWave (Axis)
open scoped ContDiff

variable {s k : ℕ} (hs : 6 ≤ s)

theorem matrixSmooth (hk : k ≤ s) (A : Component → H → H) (q : H)
    (h : ∀ a, ContDiffAt ℝ ∞ (A a) q) :
    ContDiffAt ℝ ∞ (fun v => matrix hs hk (fun a => A a v)) q :=
  ContDiffAt.sum (fun a _ => (TorusProduct.mul (column a) hs hk).contDiff.contDiffAt.comp q (h a))

theorem restoreSmooth (x : H → H) (d : Axis → H → H) (q : H)
    (hx : ContDiffAt ℝ ∞ x q) (hd : ∀ i, ContDiffAt ℝ ∞ (d i) q) :
    ContDiffAt ℝ ∞ (fun v => TorusProduct.restore (x v) (fun i => d i v)) q :=
  ((lower 1).contDiff.contDiffAt.comp q hx).sub
    (ContDiffAt.sum (fun i _ => (gradient i).contDiff.contDiffAt.comp q (hd i)))

abbrev Response := Components → Components

def Realizes (h : 3 ≤ s) (k : ℕ) (f : Response) (g : H → H) :=
  ∀ q, Regular h f q → ContDiffAt ℝ ∞ g q ∧
    ∀ᵐ z ∂volume48, read k (g q) z = f (position h q z)

def partialAt (f : Response) (a : Component) (v : Components) := fderiv ℝ f v (basis a)

theorem existsMap (hk : k ≤ s) (f : Response) :
    ∃ g, Realizes (s := s) (by omega) k f g := by
  induction k generalizing f with
  | zero =>
    let b : 3 ≤ s := by omega
    refine ⟨fun v => encode (compose f (position b v)),fun q h => ⟨?_,?_⟩⟩
    · exact encode.contDiff.contDiffAt.comp q
        ((smooth h).comp q (position b).contDiff.contDiffAt)
    · filter_upwards [encoded (compose f (position b q))] with z e
      rw [e,value (fun z => (h z).continuousAt)]
  | succ k ih =>
    let b : 3 ≤ s := by omega
    have l : k ≤ s := by omega
    obtain ⟨x,hx⟩ := ih l f
    choose A hA using fun a => ih l (partialAt f a)
    let D := fun v => matrix hs l (fun a => A a v)
    let d := fun i v => D v (gradient i v)
    refine ⟨fun v => TorusProduct.restore (x v) (fun i => d i v),?_⟩
    intro q h
    have hcol (a : Component) : Regular b (partialAt f a) q := fun z =>
      ((h z).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    constructor
    · have e := matrixSmooth hs l A q (fun a => (hA a q (hcol a)).1)
      exact restoreSmooth x d q (hx q h).1 fun i =>
        e.clm_apply (gradient i).contDiff.contDiffAt
    · apply raiseOrder b h (x q) (fun i => d i q) (hx q h).2
      intro i
      exact acts hs l (fun a => A a q) (fun z => fderiv ℝ f (position b q z))
        (fun a => (hA a q (hcol a)).2) (gradient i q)


def lift (F : Components → Mat) (v : H) : H →L[ℝ] H :=
  matrix hs le_rfl fun a => (existsMap hs le_rfl (fun w => F w (basis a))).choose v

def onField (F : Components → Mat) (q : H) :=
  ∀ z, ContDiffAt ℝ ∞ F (position (s := s) (by omega) q z)

variable {F : Components → Mat} {q : H}

theorem lifted (h : onField hs F q) :
    ContDiffAt ℝ ∞ (lift hs F) q ∧ ∀ v, ∀ᵐ z ∂volume48,
      read s (lift hs F q v) z = F (position (s := s) (by omega) q z) (read s v z) := by
  let A := fun a => (existsMap hs le_rfl (fun w => F w (basis a))).choose
  have col (a : Component) := (existsMap hs le_rfl (fun w => F w (basis a))).choose_spec q
    (fun z => (h z).clm_apply contDiffAt_const)
  exact ⟨matrixSmooth hs le_rfl A q (fun a => (col a).1),
    acts hs le_rfl (fun a => A a q) _ (fun a => (col a).2)⟩

theorem onto (h : onField hs F q)
    (hinv : ∀ z, (F (position (s := s) (by omega) q z)).IsInvertible) :
    Function.Surjective (lift hs F q) := by
  have g : onField hs (fun v => (F v).inverse) q :=
    fun z => ((hinv z).contDiffAt_map_inverse (n := ∞)).comp _ (h z)
  intro v
  let y := lift hs (fun w => (F w).inverse) q v
  refine ⟨y,TorusProduct.unique (k := s) ?_⟩
  filter_upwards [(lifted hs h).2 y,(lifted hs g).2 v] with z a b
  change read s y z = _ at b
  rw [a,b]
  exact ((hinv z).inverse_apply_eq.mp rfl).symm
end Gravity.TorusResponse
