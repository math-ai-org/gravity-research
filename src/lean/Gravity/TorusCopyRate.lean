module
public import Gravity.TorusPreparation

/-! The finite-copy estimate (3.6) for any Schwartz symbol, including
all smooth compactly supported readouts. The constant precedes the
choice of initial data and trajectory. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCopyRate
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusScheme TorusLegendre TorusLimit TorusDynamical
open SpinWave SpinFourier SpinRows SpinCopy SpinChart SpinRealization SpinContinuum
open Filter Set Realization SpinSymbol
open scoped ContDiff ComplexConjugate

variable {s m : ℕ} {C : Coefficients} (L : Apparatus s C m)
def generator (J : ℕ) :=
  (J : ℝ) • quantize (average L.o (rows m*J)) L.f

def rms (f : Test (Fin L.m)) (J : ℕ) (z x : Modes m) (t : ℝ) :=
  let ψ := state L.o (rows m) J L.f (row (chart m) z) t
  ‖quantize (average L.o (rows m*J)) f ψ -
    f (data L.o (row (chart m) x)) • ψ‖

def Bound :=
  (∀ J, IsSelfAdjoint (generator L J)) ∧
  ∀ (f : Test (Fin L.m)) (T : Slab), ∃ K : ℝ, 0 ≤ K ∧
    ∀ Z, Trajectory (chart m) (domain (system s C) s m)
      (restricted (resolution s C) m) Z T → ∀ J : ℕ, 0 < J → ∀ t, t ∈ T.closed →
        rms L f J (Z 0) (Z t) t ≤ K / Real.sqrt J

theorem bound : Bound L := by
  refine ⟨fun J => IsSelfAdjoint.smul (show IsSelfAdjoint (J : ℝ) from star_trivial _)
    (SpinFourier.hermitian (SpinRows.hermitian L.ho _) L.f L.hf),?_⟩
  intro f T
  obtain ⟨c,law⟩ := SpinExistence.constants L.ho L.span
  let A := ∑ a, ‖L.o a‖
  have p : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have op (a : Fin L.m) : ‖L.o a‖ ≤ A := Finset.single_le_sum
    (fun i _ => norm_nonneg (L.o i)) (Finset.mem_univ _)
  let K := (readCost f * (2*A)) * Real.exp (driftCost L.f (scaled (rows m) c) A*T.radius)
  have h : 0 ≤ K := mul_nonneg (mul_nonneg (readNonneg _) (by positivity)) (Real.exp_pos _).le
  refine ⟨K / Real.sqrt (rows m),by positivity,?_⟩
  intro Z path J j t ht
  let q := fun t => row (chart m) (Z t)
  have u (t : ℝ) (b : t ∈ T.closed) : ‖q t‖ = 1 :=
    chartUnit _ (regular _ _ _ _ (path t b).1)
  have d (t : ℝ) (b : t ∈ T.closed) (a : Fin L.m) :
      HasDerivAt (fun r => coordinates L.o (q r) a)
        (field L.f (scaled (rows m) c) (coordinates L.o (q t)) a) t := by
    obtain ⟨mem,v,dz,ham⟩ := path t b
    exact canonical (chart m) L.ho law dz (regular _ _ _ _ mem)
      ((smooth _ _ _ _ mem).self_of_nhds.differentiableAt (by simp)) ham (L.rep _ mem) a
  have e := projectedEstimate L.ho law (rowPos m) j L.hf f u d p op t ht
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)] at e
  exact e.trans_eq (by unfold K;ring)

variable {L}
def Prepared (D : ∀ m, Apparatus s C m) (z : ∀ m, Modes m)
    (Z : ∀ m, ℝ → Modes m) (T : Slab) :=
  ∀ᶠ m in atTop, ∀ f : Test (Fin (D m).m), ∃ K : ℝ, 0 ≤ K ∧
    ∀ J : ℕ, 0 < J → ∀ t, t ∈ T.closed → rms (D m) f J (z m) (Z m t) t ≤ K / Real.sqrt J

theorem prepared {D : ∀ m, Apparatus s C m} (d : ∀ m, Bound (D m))
    {z : ∀ m, Modes m} {Z : ∀ m, ℝ → Modes m} {T : Slab}
    (init : ∀ m, Z m 0 = z m) (tr : FiniteFlow s C Z T) : Prepared D z Z T := by
  filter_upwards [tr] with m traj
  intro f
  obtain ⟨K,h,b⟩ := (d m).2 f T
  rw [← init m]
  exact ⟨K,h,b (Z m) traj⟩

end Gravity.TorusCopyRate
