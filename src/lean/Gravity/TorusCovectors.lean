module
public import Gravity.TorusMaterial

/-! Identify a symmetric momentum by its eleven coordinate tests.
Both the kinetic and spatial terms are computed before the inverse
Legendre transform. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCovectors
open HarmonicDensity HarmonicJets TorusFrame TorusCoordinates TorusMaterial
open HarmonicSymbol (momentum)

theorem testPair {p : Value} (hp : Sym p) (i j : Index) :
    HarmonicSymbol.dual p (dyad i j + dyad j i).1 (dyad i j + dyad j i).2 =
      2 * (sign i * sign j) * p.1 i j := by
  simp [HarmonicSymbol.dual,HarmonicSymbol.contraction,dyad,mul_add,Finset.sum_add_distrib,
    ite_and,← hp i j]
  ring

theorem separate (e : Tetrad) {p q : Value} (hp : Sym p) (hq : Sym q)
    (h : ∀ y, HarmonicSymbol.dual p ((frame e).forward y).1 ((frame e).forward y).2 =
      HarmonicSymbol.dual q ((frame e).forward y).1 ((frame e).forward y).2) : p = q := by
  have a (w : Value) (hw : Sym w) :
      HarmonicSymbol.dual p w.1 w.2 = HarmonicSymbol.dual q w.1 w.2 := by
    simpa only [complete e hw] using h ((frame e).back w)
  apply Prod.ext
  · funext i j
    have s : Sym (dyad i j + dyad j i) := by
      intro k l
      simp only [dyad,Prod.fst_add,Pi.add_apply]
      simp only [and_comm,add_comm]
    have g := a _ s
    rw [testPair hp,testPair hq] at g
    have nz (b : Index) : sign b ≠ 0 := by unfold sign; split <;> norm_num
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero (nz i) (nz j))) g
  · simpa [HarmonicSymbol.dual,HarmonicSymbol.contraction] using a (0,1) (fun _ _ => rfl)

theorem kinetic (B : ℝ) (e : Tetrad) (v : Components) :
    covector (frame e) (point B e (time e) (time e) v) =
      momentum B |e.R.det| (time e) ((frame e).forward v).1 ((frame e).forward v).2 := by
  have h : Sym (momentum B |e.R.det| (time e) ((frame e).forward v).1 ((frame e).forward v).2) := by
    intro i j
    have r : η i j = η j i := by by_cases b : i = j <;> simp [η,b,Ne.symm]
    simp only [momentum,Pi.smul_apply,HarmonicJets.reverse,r,(frame e).symmetric v i j]
  refine separate e ?_ h ?_
  · exact representSym _
  intro w
  rw [TorusFrame.dual,test,HarmonicCone.diagonal _ _ _ ((frame e).symmetric v)
    ((frame e).symmetric w),HarmonicSymbol.pairing]

theorem mixed (B : ℝ) (e : Tetrad) (g : Fin 3 → Components) :
    covector (frame e) (∑ i, point B e (time e) (fun a => e.E a i.succ) (g i)) =
      offset B |e.R.det| (time e)
        (∑ i, direction (fun a => e.E a i.succ) ((frame e).forward (g i))) := by
  refine separate e ?_ ?_ ?_
  · exact representSym _
  · exact representSym _
  intro w
  rw [TorusFrame.dual,offset,duality _ ((frame e).symmetric w)]
  simp only [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [test,HarmonicCone.block,cross,LinearMap.comp_apply,LinearMap.add_apply,
    map_sum,LinearMap.sum_apply,Finset.sum_add_distrib]

end Gravity.TorusCovectors
