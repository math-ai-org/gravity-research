module
public import Gravity.ClockEinsteinKoszul

/-! Curvature in a moving frame. In component a b c d the first
two arguments differentiate e_c, and d is the output index. The last
two arguments are the directional derivatives of ω(b,c,d) and ω(a,c,d).
The contractions use one representative of each independent slot. -/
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

def component (a b c d : Index) (left right : ℝ) :=
  left - right + ∑ e, (z.omega b c e * z.omega a e d -
    z.omega a c e * z.omega b e d - z.comm a b e * z.omega e c d)

def tidal (i j : I) :=
  z.component none (some j) (some i) none (curvature z.bend j i) (z.da j i)

def crossR (i j k : I) :=
  z.component (some i) (some j) none (some k) (z.slope i k j) (z.slope j k i)

def spatialD (k l i j : I) :=
  Jet.christD (upper z.site.1) z.site.2.1.1 z.site.2.2.1 k l i j

def side (i j k l : I) :=
  z.component (some i) (some j) (some k) (some l) (z.spatialD i l j k) (z.spatialD j l i k)

def timeRicci := -tr (upper z.site.1) z.tidal
def vectorRicci (j : I) := ∑ i, z.crossR i j i
def spaceRicci (i j : I) := z.tidal i j + ∑ k, z.side k j i k
def scalarR := tr (upper z.site.1) z.spaceRicci - z.timeRicci

def ricci4 : Index → Index → ℝ
  | none, none => z.timeRicci
  | none, some j => z.vectorRicci j
  | some i, none => z.vectorRicci i
  | some i, some j => z.spaceRicci i j

def gradient : Index → ℝ
  | none => z.velocity 6
  | some i => z.site.2.1.2 i

def gradientNorm := ∑ a, ∑ b, z.inv4 a b * z.gradient a * z.gradient b

def einstein (a b : Index) := z.ricci4 a b - z.metric4 a b * z.scalarR / 2

def matter (a b : Index) := z.gradient a * z.gradient b - z.metric4 a b * z.gradientNorm / 2

theorem norm : z.gradientNorm = scalar z.site - (z.velocity 6)^2 := by
  simp only [gradientNorm,Fintype.sum_option,gradient,inv4,zero_mul,Finset.sum_const_zero,
    zero_add,scalar,tr,Potential.Normal.outer]
  simp only [mul_assoc,A,q,upper]
  ring

include s in
theorem spatialR (i j k l : I) :
    z.side i j k l = z.spatialD i l j k - z.spatialD j l i k +
      (z.K j k * z.W l i - z.K i k * z.W l j +
        ∑ e, (Γ z.site e j k * Γ z.site l i e - Γ z.site e i k * Γ z.site l j e)) := by
  simp only [side,component,Fintype.sum_option,z.extrinsic,z.intrinsic s,z.shapeTerm,comm,
    zero_mul,sub_zero]

include s in
theorem mixedR (i j k : I) :
    z.crossR i j k = z.slope i k j - z.slope j k i +
      ∑ e, (z.W e j * Γ z.site k i e - z.W e i * Γ z.site k j e) := by
  simp only [crossR,component,Fintype.sum_option,z.shapeTerm,z.unit,z.intrinsic s,comm,
    zero_mul,sub_zero,zero_add]

end Observer
end Gravity.ClockRecursion.Space
