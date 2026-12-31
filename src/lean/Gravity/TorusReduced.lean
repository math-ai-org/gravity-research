module
public import Gravity.TorusRicci

/-! The full nonlinear metric Euler equation before propagation
of the harmonic coordinate constraint. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusReduced
open HarmonicJets (Index)
open TorusSpacetime TorusPartial TorusCoordinateField TorusJetDensity TorusMetricFlux
open TorusJetCoefficients TorusRicci TorusRules
open scoped Matrix

def correction (X : Field) (p : Event) (i j : Index) :=
  (clock X i p * clock X j p - diff j (clock X i) p - diff i (clock X j) p) / 2

def equation (B : ℝ) (X : Field) (p : Event) :=
  ∀ i j, B * (ricci X p i j + correction X p i j) = w X p i * w X p j / 2

variable {X : Field} {I : Set ℝ} {p : Event} (B : ℝ)

theorem slot (u : smooth (J X) p) (d : good (J X p)) (k i j : Index) :
    variation B X p k i j =
      B * (-diff k (christoffel X k i j) p + if k = j then
        diff j (trace X i) p + diff j (clock X i) p else 0) := by
  have c := smoothConnection u d k i j
  have a : smooth (fun q => -christoffel X k i j q) p := ContDiffAt.neg c
  by_cases e : k = j
  · subst j
    have m := smoothTrace u d i
    have n := smoothClock u d i
    have l : V B X k i k = fun q =>
        B * (-christoffel X k i k q + (trace X i q + clock X i q)) := by
      funext q; simp only [V,momentum,flux,ite_true]; rfl
    rw [variation,l,coeff (add a (add m n)),diffAdd a (add m n),diffAdd m n,TorusRules.neg c,
      ite_eq_left rfl]
  · have l : V B X k i j = fun q => B * -christoffel X k i j q := by
      funext q; simp only [V,momentum,flux,ite_eq_right e,add_zero]; rfl
    rw [variation,l,coeff a,TorusRules.neg c,ite_eq_right e,add_zero]

theorem residual (u : smooth (J X) p) (d : good (J X p)) (i j : Index) :
    position B (J X p) i j - ∑ k, variation B X p k i j =
      B * (ricci X p i j + clock X i p * clock X j p / 2 - diff j (clock X i) p)
        - w X p i * w X p j / 2 := by
  simp only [slot B u d,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [position,source,ricci,christoffel,trace,clock,Γ,C,w]
  ring

theorem reduced (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (eq : TorusFirstVariation.equation B X p.1) : equation B X p := by
  intro i j
  have u := jetSmooth hi h t
  have a := residual B u d i j
  have b := residual B u d j i
  rw [TorusRicci.symmetric hi h t d j i] at b
  have m := entries B hi h t d eq i j
  unfold correction
  linear_combination -(a + b + m) / 2

end Gravity.TorusReduced
