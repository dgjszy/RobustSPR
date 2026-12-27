import SPR.N9.FreeEndgame.Break

/-!
# The actual cost dominates the piecewise affine test at C
-/

noncomputable section
namespace SPR.N9.FreeEndgame
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
variable {l : Lines}

def price (t : FreeUnit.Chart) := (1 + t.gain * (1 - t.w)) * t.reduced * (1 - t.m * t.R)
def due (t : FreeUnit.Chart) := t.paid * (1 - t.w)

theorem price_pos (t : FreeUnit.Chart) : 0 < price t :=
  mul_pos (mul_pos t.charge_pos t.reduced_pos) (sub_pos.mpr t.mR)

theorem bill_eq (t : FreeUnit.Chart) : due t + price t * t.bonus = t.burden := by
  rw [FreeUnit.Chart.burden,due,price]
  ring

theorem bonus_ge (t : FreeUnit.Chart) : t.mass ≤ t.bonus := by
  have hp : 0 ≤ t.C - t.m - t.b := by linarith only [t.mb]
  exact le_add_of_nonneg_right (mul_nonneg t.θp.le hp)

theorem scaled_due {y : Prices} (u : Second p t) (hd : val l.due ≤ due t)
    (hc : val l.charge ≤ price t) (hs : val y.Vs ≤ t.S * t.mass) :
    val (mulD p.s l.due + mulD l.charge y.Vs) ≤ t.S * t.burden := by
  have hh := addL (prod_lower u.s hd)
    (prod_lower hc (hs.trans (mul_le_mul_of_nonneg_left (bonus_ge t) t.sp.le)))
  refine hh.trans_eq ?_
  rw [← bill_eq]
  ring

theorem bill_le {y : Prices} (hd : val l.due ≤ due t) (hc : val l.charge ≤ price t)
    (hx : t.m + t.b ≤ val l.X0) (hm : val y.V ≤ t.mass) (ht : val y.theta ≤ t.θ) :
    bill y l t.C ≤ t.burden := by
  have he : max 0 (t.C - val l.X0) ≤ t.C - t.m - t.b := by
    apply max_le <;> linarith only [hx,t.mb]
  have hp := le_max_left (0:ℝ) (t.C - val l.X0)
  have hh : val y.V + val y.theta * max 0 (t.C - val l.X0) ≤ t.bonus :=
    add_le_add hm (mul_le_mul ht he hp t.θp.le)
  exact (add_le_add hd (mul_le_mul hc hh
    (add_nonneg (nn _) (mul_nonneg (nn _) hp)) (price_pos t).le)).trans_eq (bill_eq t)


end SPR.N9.FreeEndgame
end
