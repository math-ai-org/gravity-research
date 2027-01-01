module
public import Gravity.ClockLower

/-! Action of each centered matrix unit, including transitions between
excited modes and the depletion of the reference row. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockPackets
open ClockOccupation ClockTruncation ClockFock SpinRows SpinWave Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dilute (n : Index σ) (c : ℝ) :
    Tracks (fun N => (Real.sqrt N)⁻¹ • c • atom n N) 0 := by
  have h : Tendsto (fun N : ℕ => c / Real.sqrt N) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  simpa only [div_eq_inv_mul, mul_smul, Complex.ofReal_zero, zero_smul] using
    realScale (Tracks.ket n) h

theorem excited (a b : σ) (n : Index σ) :
    Tracks (fun N => (Real.sqrt N)⁻¹ • move N (some a) (some b) (atom n N)) 0 := by
  by_cases eq : a = b
  · subst b
    apply (dilute n (n a)).equal
    filter_upwards with N
    rw [atom, number, show fill N n (some a) = n a from rfl]
    simp only [← Complex.coe_smul, Complex.ofReal_natCast]
  by_cases z : n a = 0
  · apply Tracks.zero.equal
    filter_upwards with N
    rw [atom, emptyMode (some b) (show fill N n (some a) = 0 from z), smul_zero]
    rfl
  let m := lower a n
  have rise : raise a m = n := restore a n z
  apply (dilute (raise b m) (Real.sqrt ((n a:ℝ) * (n b + 1)))).equal
  filter_upwards [eventually_gt_atTop (count m)] with N h
  have u := step a h
  rw [rise] at u
  have t : Transfer (some a) (some b) (fill N n) (fill N (raise b m)) := by
    intro i
    have p := u i
    have q := step b h i
    omega
  rw [atom, atom, transition t (by simpa using eq)]
  rfl

def vac (a b : Option σ) : ℂ := if a = none ∧ b = none then 1 else 0

def centeredUnit (N : ℕ) (a b : Option σ) : Op (Many (Option σ) N) :=
  (Real.sqrt N)⁻¹ • (move N a b - ((N : ℂ) * vac a b) • 1)

theorem depletion (n : Index σ) :
    Tracks (fun N => centeredUnit N none none (atom n N)) 0 := by
  apply (dilute n (-(count n : ℝ))).equal
  filter_upwards [eventually_ge_atTop (count n)] with N h
  have e : (fill N n none:ℂ) - N = -(count n:ℂ) := by
    rw [fill, Nat.cast_sub h]
    ring
  simp only [centeredUnit, vac, and_self, ite_true, mul_one, smul_apply, sub_apply, number, atom,
    show ∀ w : Many (Option σ) N, (1 : Op (Many (Option σ) N)) w = w from fun _ => rfl,
    ← sub_smul, e, ← Complex.coe_smul, Complex.ofReal_neg, Complex.ofReal_natCast]

def shiftMap (s : Shift σ) : Amplitudes σ →ₗ[ℂ] Amplitudes σ where
  toFun := applyShift s
  map_add' x y := by ext; simp [applyShift, mul_add]
  map_smul' c x := by ext; simp [applyShift, mul_left_comm]

def limiting : Option σ → Option σ → Amplitudes σ →ₗ[ℂ] Amplitudes σ
  | none, some b => shiftMap (create b)
  | some a, none => shiftMap (annihilate a)
  | _, _ => 0

theorem onAtom (a b : Option σ) (n : Index σ) :
    Tracks (fun N => centeredUnit N a b (atom n N)) (limiting a b (basis n)) := by
  cases a <;> cases b
  · exact depletion n
  · simpa [centeredUnit, vac, limiting] using! forwards _ n
  · simpa [centeredUnit, vac, limiting] using! backwards _ n
  · simpa [centeredUnit, vac, limiting] using! excited _ _ n

theorem action {u : Family σ} {x : Amplitudes σ} (a b : Option σ) (h : Tracks u x) :
    Tracks (fun N => centeredUnit N a b (u N)) (limiting a b x) := by
  induction h with
  | ket n => exact onAtom a b n
  | zero => simp only [Pi.zero_apply, map_zero]; exact Tracks.zero
  | add _ _ i j =>
    simp only [Pi.add_apply, map_add]
    exact i.add j
  | scale _ l i =>
    simp only [map_smul]
    exact i.scale l
  | equal _ e i => exact i.equal (e.mono fun _ h => by rw [h])

end Gravity.ClockPackets
