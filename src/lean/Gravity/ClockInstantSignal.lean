module
public import Gravity.ClockInstantOrbit

/-! Use the clock vector at the same Sobolev order as a perturbation.
Its derivative contributes to the rate pulse even at time zero. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox.Initial
open TorusModes TorusLegendre TorusScheme TorusTail
open TorusParseval (K Torus)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusConcrete (model)
open TorusCauchyLimit (coupling)
open HarmonicJets (Index)
open ClockSource (rate gauge adm)
open SpatialEnergy (Op)
open Filter Set Topology LegendreFlow
open scoped ContDiff
variable {s n : ℕ} {B g t : ℝ} {T S : Slab} {I : Set ℝ} {C : Coefficients}
  {L : ℕ → ℝ → Op Phase} {U V W : ℝ → Phase} {D : Data} {R : Field}

variable {h : 6 ≤ 2*n} {x y : Phase} {j : K × Index}
variable (hg : g ≠ 0) (sol : Evolution (coupling g) D T R)
  (op : Operators (2*n) (model (coupling g) h) T (lift (coupling g) h R) L)
  (p : Orbit h g T R x)

def frame (h : 6 ≤ 2*n) (B : ℝ) (R : Field) (j : K × Index) :=
  rate h n 0 (lift B h R) (gauge B j.2) j.1

def clock (h : 6 ≤ 2*n) (g : ℝ) (R : Field) (j : K × Index) :=
  vertical h (lift (coupling g) h R) (coupling g) j 0

def sendAt (h : 6 ≤ 2*n) (g : ℝ) (R : Field) (L : ℕ → ℝ → Op Phase)
    (j : K × Index) (b : Bool) :=
  inserted h (lift (coupling g) h R) (coupling g) L (j.1,b,j.2) 0

include sol
theorem frameLaw (h : 6 ≤ 2*n) (j : K × Index) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ClockTranslation.Generates h (coupling g)
      (lift (coupling g) h R t) (frame h (coupling g) R j t) j := by
  obtain ⟨S,c,_,b⟩ := window h sol (gaugeRegular h _ j.2)
  filter_upwards [Icc_mem_nhds (c T.zero).1 (c T.zero).2] with t ht w
  exact ClockSource.generates h b ht n j.1 w

theorem frameValue (h : 6 ≤ 2*n) (j : K × Index) :
    smoother (2*n) (frame h (coupling g) R j 0) = clock h g R j := by
  obtain ⟨S,c,w,b⟩ := window h sol (gaugeRegular h _ j.2)
  exact rateOrder h w b j.1 n 0 (Ioo_subset_Icc_self (c T.zero))

theorem frameSmooth (h : 6 ≤ 2*n) (j : K × Index) : RegularSeed (clock h g R j) :=
  (seedSmooth h sol (gaugeRegular h _ j.2) T.zero j.1 0).drop 2

theorem frameDiff (h : 6 ≤ 2*n) (j : K × Index) :
    HasDerivAt (frame h (coupling g) R j)
      (rate h n 1 (lift (coupling g) h R) (gauge (coupling g) j.2) j.1 0) 0 :=
  ClockSource.next h (ClockSource.gaugeBackground h sol j.2) T.zero n 0 j.1

include op in
theorem pulseAt (q : Orbit h g T R (clock h g R j)) :
    smoother (2*n) (deriv q.u 0 - deriv (frame h (coupling g) R j) 0) =
      sendAt h g R L j true := by
  obtain ⟨S,c,w,b⟩ := window h sol (gaugeRegular h _ j.2)
  rw [map_sub, q.transport op (show smoother 2
    (rate h 1 0 (lift (coupling g) h R) (gauge (coupling g) j.2) j.1 0) =
      clock h g R j from rfl), (frameDiff sol h j).deriv,
    rateOrder h w b j.1 n 1 (Ioo_subset_Icc_self (c T.zero))]
  unfold sendAt inserted initial
  simp only [ite_true, map_sub,front,clocks,← TorusOrders.add]

end Gravity.ClockApprox.Initial
