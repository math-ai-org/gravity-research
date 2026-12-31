module
public import Gravity.TorusCarrier

/-! A local energy identity without second derivatives of the
unknown in the source term. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEnergyCurrent
open HarmonicJets (Index)
open TorusPartial TorusSpacetime TorusBianchi TorusRules TorusBalance
open TorusCoordinateField (M)
open TorusCarrier TorusPositive
open scoped Matrix

def current (X : Field) (f : Event → ℝ) (i : Index) (q : Event) :=
  2 * (F X f 0 q * F X f i q) - m X 0 i q * TorusCarrier.norm X f q

def source (X : Field) (p : Event) (v : State) :=
  2 * ((∑ i, first X p v i 0 * (M X p *ᵥ v.2) i) + (M X p *ᵥ v.2) 0 * force X p v) -
  ((∑ i, diff i (m X 0 i) p * (v.2 ⬝ᵥ M X p *ᵥ v.2 + v.1*v.1)) +
    ∑ i, M X p 0 i * lower X p v i)

theorem value (X : Field) (f : Event → ℝ) (p : Event) :
    current X f 0 p = energy (M X p) (state f p) := by
  rw [current,energy,flux,mul_assoc]
  rfl

variable {I : Set ℝ} {X : Field} {p : Event} {f : Event → ℝ}
  (s : Region I X) (t : p.1 ∈ I) (a : smooth f p)
include s t a

theorem derivative (i : Index) :
    diff i (current X f i) p =
      2 * (((first X p (state f p) i 0 + second X f p i 0) * F X f i p) +
        F X f 0 p * diff i (F X f i) p) -
      (diff i (m X 0 i) p * TorusCarrier.norm X f p +
        M X p 0 i * (2 * (∑ j, diff i (grad f j) p * F X f j p) +
          lower X p (state f p) i)) := by
  have h := smoothF s t a
  have b := mul (h 0) (h i)
  have c := metric s t 0 i
  have d := normSmooth s t a
  unfold current
  rw [diffSub (mul (constant _) b) (mul c d),coeff b,diffMul (h 0) (h i),diffMul c d,
    TorusCarrier.derivative s t a i 0,normDerivative s t a]
  rfl

theorem balance (law : linearWave X f p) :
    TorusIntegral.divergence (current X f) p = source X p (state f p) := by
  have e : (∑ i, diff i (F X f i) p) = force X p (state f p) := law
  have v (i : Index) : M X p 0 i * (2 * (∑ j, diff i (grad f j) p * F X f j p)) =
      2 * (M X p 0 i * (∑ j, diff i (grad f j) p * F X f j p)) := by ring
  have b (i : Index) : (M X p *ᵥ (state f p).2) i = F X f i p := rfl
  have g : (state f p).2 ⬝ᵥ M X p *ᵥ (state f p).2 + (state f p).1 * (state f p).1 =
      TorusCarrier.norm X f p := rfl
  simp only [TorusIntegral.divergence,derivative s t a,Finset.sum_sub_distrib,
    add_mul,mul_add,v,Finset.sum_add_distrib,← Finset.mul_sum,e,cancel a X,source,b,g]
  ring

end Gravity.TorusEnergyCurrent
