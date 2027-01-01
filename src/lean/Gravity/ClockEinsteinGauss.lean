module
public import Gravity.ClockEinsteinTidal

/-! Gauss contraction and the spatial Ricci block in the normal frame. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)

namespace Observer
variable (z : Observer) (s : compatible z.site) (p : z.q.PosDef)

include s
theorem dSym (a b i j : I) : z.spatialD a b i j = z.spatialD a b j i := by
  unfold spatialD Jet.christD
  have e (c : I) (G : Triple) (v : ∀ k, sym (G k)) :
      Jet.lower G c i j = Jet.lower G c j i := by
    rw [Jet.lower,Jet.lower,v c i j,add_comm]
  simp only [Jet.christ,e _ _ s.1,e _ _ (s.2 a)]

theorem gauss (i j : I) :
    (∑ k, z.side k j i k) =
      ricci z.site i j + z.W.trace * z.K i j - (z.K*z.W) i j := by
  have e : (∑ k, ∑ l, (Γ z.site l j i * Γ z.site k k l -
      Γ z.site l k i * Γ z.site k j l)) =
      ∑ k, ∑ l, (Γ z.site k i j * Γ z.site l k l - Γ z.site k i l * Γ z.site l j k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [gammaSym s k j i,gammaSym s l l k,gammaSym s k l i]
  simp only [z.spatialR s,z.dSym s _ _ j i,z.dSym s j _ _ i,
    Finset.sum_add_distrib,e]
  unfold ricci Jet.curv
  simp only [spatialD,Γ,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,z.kSym j i,z.kSym _ i,
    Finset.sum_mul,mul_comm (z.W _ _) (z.K _ _)]
  ring

theorem spaceBlock :
    Matrix.of z.spaceRicci = Matrix.of (ricci z.site) + z.W.trace • z.K - z.K*z.W +
      Matrix.of z.tidal := by
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
    spaceRicci,z.gauss s]
  ring

include p in
theorem spatialProjection :
    Matrix.of z.spaceRicci = Matrix.of (ricci z.site) + z.normalK +
      z.W.trace • z.K - (2:ℝ) • (z.K*z.W) - Matrix.of z.accelerationD := by
  rw [z.spaceBlock s,z.tidalEq s p,two_smul]
  abel

end Observer
end Gravity.ClockRecursion.Space
