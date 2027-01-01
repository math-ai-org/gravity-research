module
public import Gravity.ClockAdapted

/-! Use real coefficients in the normalized test basis. Components of
the two pulse families have independent coefficients in the same ball. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open ClockQuadratureTime
open scoped ComplexConjugate ComplexInnerProductSpace
variable {σ τ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

structure Tests (ι κ : Type) [Fintype ι] where
  C : κ → Test ι
  G : κ → Test ι
  realC : ∀ i z, conj (C i z) = C i z
  realG : ∀ i z, conj (G i z) = G i z

structure Transport (n : ℕ) (c : ι → ι → ι → ℝ) (H : Test ι) (p : Tests ι κ) where
  X : ℝ → Space ι → Space ι
  start : ∀ x, X 0 x = x
  group : ∀ t s x, X (t+s) x = X t (X s x)
  ode : ∀ x, HasDerivAt (fun t => X t x) (velocity (scaled n c) H x) 0
  Y : ℝ → κ → Test ι
  continuous : ∀ i, Continuous (fun t => Y t i)
  pull : ∀ t i x, Y t i x = jointSymbol (scaled n c) H (p.C i) (p.G i) (X t x)

def mix (f : κ → Test ι) (r : κ → ℝ) := ∑ i, r i • f i

omit [DecidableEq ι] in
theorem mixReal {f : κ → Test ι} (h : ∀ i z, conj (f i z) = f i z)
    (r : κ → ℝ) (z : Space ι) : conj (mix f r z) = mix f r z := by
  simp only [mix,sum_apply,smul_apply,map_sum,← Complex.coe_smul,smul_eq_mul,
    map_mul,Complex.conj_ofReal,h]

def ball (κ : Type) [Fintype κ] := {r : κ → ℝ | ∑ i, r i^2 ≤ 1}

theorem ballCompact : IsCompact (ball κ) := by
  have h : IsClosed (ball κ) := isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc (a := (-1 : κ → ℝ)) (b := 1)).of_isClosed_subset h ?_
  intro r hr
  have e (i : κ) : r i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => r j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hr
  exact ⟨fun i => show -1 ≤ r i by nlinarith [e i],fun i => show r i ≤ 1 by nlinarith [e i]⟩

variable {n : ℕ} {c : ι → ι → ι → ℝ} {H : Test ι} {p : Tests ι κ}
  (L : Transport n c H p)

theorem mixPull (t : ℝ) (r : κ → ℝ) (x : Space ι) :
    mix (L.Y t) r x = jointSymbol (scaled n c) H (mix p.C r) (mix p.G r) (L.X t x) := by
  rw [jointSymbol,add_apply,principalApply _ _ (mixReal p.realG r),
    linearVelocity r p.G p.realG _ (mixReal p.realG r) rfl]
  simp only [mix,sum_apply,smul_apply,L.pull,jointSymbol,add_apply,
    principalApply _ _ (p.realG _),smul_add,Finset.sum_add_distrib,map_sum,map_smul]

def assembler (o : ι → Op (ClockPackets.One σ)) (ho : ∀ i, IsSelfAdjoint (o i))
    (law : LieLaw o 1 c) (pos : 0 < n) (real : ∀ z, conj (H z) = H z) :
    Device σ ι (κ → ℝ) where
  n := n
  positive := pos
  o := o
  c := c
  self := ho
  law := law
  H := H
  realH := real
  K := ball κ
  compact := ballCompact
  C := mix p.C
  G := mix p.G
  realC := mixReal p.realC
  realG := mixReal p.realG
  continuousG := by unfold mix; fun_prop
  X := L.X
  start := L.start
  group := L.group
  velocityAtZero := L.ode
  F := fun t => mix (L.Y t)
  regular := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul ((L.continuous i).comp continuous_fst)
  pull := mixPull L

variable [DecidableEq κ]

def unitTest (i : κ) : κ → ℝ := Pi.single i 1

omit [DecidableEq ι] in
theorem mixUnit (f : κ → Test ι) (i : κ) : mix f (unitTest i) = f i := by
  simp [mix,unitTest,Pi.single_apply,ite_smul]

theorem basisTests (o : ι → Op (ClockPackets.One σ)) (ho : ∀ i, IsSelfAdjoint (o i))
    (law : LieLaw o 1 c) (pos : 0 < n) (real : ∀ z, conj (H z) = H z) :
    resolves (assembler L o ho law pos real) unitTest := by
  intro r hr
  refine ⟨r,hr,?_,?_⟩ <;> simp only [assembler,mixUnit] <;> rfl

end Gravity.ClockDecode
