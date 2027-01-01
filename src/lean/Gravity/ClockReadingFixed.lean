module
public import Gravity.ClockReadingMomentum

/-! In the Lie-derivative reading hold X, not the covector Y, fixed.
Compute the second smearing by lowering that same X with the varied
metric. The test is a variation of the metric at fixed φ and P. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}
open Potential (Site metric)
variable {π : B →L[ℝ] Site}
variable {z : State B} {g : Curve B}
open Potential (density volumeAt upper At)
variable {F : Potential.Normal.Polynomial} {Ω : Set B}

namespace Chart
variable (c : Chart B)

def field (π : B →L[ℝ] Site) (t : ℝ) (y : Patch) := (π (c.b t y)).1

def dilation (π : B →L[ℝ] Site) (J : Prolongation B) (O : Set Patch) :=
  ∀ᶠ t in 𝓝 0, ∀ y ∈ O, c.b t y = J.op (c.field π t) y ∧
    Potential.At (π ∘ c.b t) (c.g t) y ∧
    metric (c.field π t y) = (1+t) • metric (c.field π 0 y) ∧
    c.field π t y 6 = c.field π 0 y 6

def indexed (π : B →L[ℝ] Site) (t : ℝ) (N M : Patch → ℝ) (i : I) (x : Patch) :=
  ∑ j, metric (c.field π t x) i j *
    (∑ k, upper (c.field π 0 x) j k * Y N M k x)

def lie (π : B →L[ℝ] Site) (t : ℝ) (N M : Patch → ℝ) (x : Patch) :=
  Geometry.encode ((c.g t).cov (c.indexed π t N M) x)
    (∑ i, (c.g t).u x i * c.indexed π t N M i x)

def measures (π : B →L[ℝ] Site) (J : Prolongation B) (H : B → X → ℝ)
    (P : Patch → X) (O : Set Patch) :=
  ∀ N M, test O N → test O M → ∃ a,
    HasDerivAt (fun t => normal J H (c.b t) P N M) a 0 ∧
    HasDerivAt (fun t => shiftValue P (c.lie π t N M)) a 0

theorem sameVector (d : c.dilation π J O) (n : test O N) (m : test O M) :
    ∀ᶠ t in 𝓝 0, c.indexed π t N M = (1+t) • Y N M := by
  filter_upwards [d] with t ht
  funext i y
  by_cases h : y ∈ O
  · let A := metric (c.field π 0 y)
    have p : A.PosDef := (d.self_of_nhds y h).2.1.pos
    have e := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr p.det_pos.ne')
    have f (k : I) : ∑ j, A i j * upper (c.field π 0 y) j k = if i = k then 1 else 0 := by
      have r := congrArg (fun L : Potential.Mat => L i k) e
      rw [Matrix.mul_apply,Matrix.one_apply] at r
      exact r
    rw [indexed,(ht y h).2.2.1]
    simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    unfold A at f
    simp [← Finset.sum_mul,f,ite_mul]
  have nil (k : I) : Y N M k y = 0 := by
    simp [Y,lapsePair,(n.2.2 y h).self_of_nhds,(m.2.2 y h).self_of_nhds]
  simp [indexed,nil]

theorem read (d : c.dilation π J O) (a : c.measures π J H P O) :
    c.momentumReading J H P O := by
  intro N M n m
  obtain ⟨k,h,f⟩ := a N M n m
  refine ⟨k,h,f.congr_of_eventuallyEq ?_⟩
  filter_upwards [c.sameVector d n m] with t ht
  have eq : c.lie π t N M = fixed (c.g t) t N M := by
    funext y
    rw [lie,ht]
    rfl
  rw [eq]

end Chart

end Reading
end Gravity.ClockRecursion
