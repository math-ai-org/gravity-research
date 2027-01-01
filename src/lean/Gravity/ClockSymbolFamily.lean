module
public import Gravity.ClockSymbolWindow

/-! Jointly smooth compactly supported real symbols. Both pulse
families may use the same window on the row chart. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open SpinChart SpinWave SpinFourier SpinRows SpinCopy SpinSymbol Complex
open scoped ComplexInnerProductSpace ComplexConjugate
variable {ι σ : Type} [Fintype σ] [Fintype ι]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {C : Chart V σ n} {o : ι → Op (Row σ)} {K : Set V}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Symbols (ι P : Type) [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  op : P →ₗ[ℝ] Test ι
  smooth : ContDiff ℝ ∞ (fun x : P × Space ι => op x.1 x.2)
  real : ∀ p y, conj (op p y) = op p y
  support : ∃ S : Set (Space ι), IsCompact S ∧ ∀ p, tsupport (op p) ⊆ S

variable (w : Window C o K) (H : P →ₗ[ℝ] (V → ℝ))
  (d : ContDiff ℝ ∞ (fun x : P × V => H x.1 x.2))

def read (p : P) (y : Space ι) : ℂ := ↑(w.β y * H p (w.D y))

include d in
theorem jointRead : ContDiff ℝ ∞ (fun a : P × Space ι => read w H a.1 a.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  rcases w.localD a.2 with k | z
  · have dg : ContDiffAt ℝ ∞ (fun x : P × Space ι => (x.1,w.D x.2)) a :=
      contDiffAt_fst.prodMk (k.comp a contDiffAt_snd)
    have h := d.contDiffAt.comp a dg
    exact ofRealCLM.contDiff.contDiffAt.comp a
      ((w.smooth.comp contDiff_snd).contDiffAt.mul h)
  refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually z] with b hb
  simp [read,hb]

theorem readSupport (p : P) : tsupport (read w H p) ⊆ tsupport w.β := by
  apply closure_mono
  exact fun x hx => show w.β x ≠ 0 from fun he => hx (by simp [read,he])

theorem compactRead (p : P) : HasCompactSupport (read w H p) :=
  IsCompact.of_isClosed_subset w.compact (isClosed_tsupport _) (readSupport w H p)

def image (d : ContDiff ℝ ∞ (fun x : P × V => H x.1 x.2)) (p : P) : Test ι :=
  (compactRead w H p).toSchwartzMap ((jointRead w H d).comp
    ((contDiff_const (c := p)).prodMk contDiff_id))

def lift (d : ContDiff ℝ ∞ (fun x : P × V => H x.1 x.2)) : Symbols ι P where
  op := {
    toFun := image w H d
    map_add' := by
      intro p q
      ext y
      change read w H (p+q) y = read w H p y + read w H q y
      simp [read,mul_add]
    map_smul' := by
      intro c p
      ext y
      change read w H (c • p) y = c • read w H p y
      simp [read,real_smul,mul_left_comm] }
  smooth := jointRead w H d
  real _ _ := conj_ofReal _
  support := ⟨tsupport w.β,w.compact,readSupport w H⟩

include d in
theorem faithful (p : P) (x : V) (hx : x ∈ K) :
    Represents C o ((lift w H d).op p) (H p) x := by
  filter_upwards [w.correct x hx] with u hu
  intro a
  change (read w H p (data o u)).re = _
  simp [read,(hu a).1,(hu a).2]

end Gravity.ClockBall
