import SPR.N9.SingleRatio.Compare

/-!
# Full lower bounds at the two physical points
-/

noncomputable section
namespace SPR.N9.SingleRatio
open SingleScale Dyadic SingleCalc WindowProof

def crossD (x G R c T rat : ℕ) :=
  let base := mulD (leading x R c)
    (hi (inc (G - scale) (divD scale T - scale)) (scale - rat))
  hi base (lo (SingleCalc.residue x G R c scale) (SingleCalc.residue T G R c scale))

def weightD (x X G R c e : ℕ) :=
  lo (SingleCalc.residue x G R c e) (SingleCalc.residue X G R c e)

variable {t : Layout} {x X G R c e T rat : ℕ}

theorem cross_le (hx : val x ≤ t.X) (hG : t.s ≤ val G) (hR : t.r ≤ val R)
    (hc : val c ≤ t.c) (hT : t.T ≤ val T) (hr : ratio t ≤ val rat) :
    val (crossD x G R c T rat) ≤ t.cross := by
  have hh := hx.trans t.XV.le
  apply lower_hi
  · rw [cross_factor]
    exact prod_lower (leading_le hR hc hh (cV t))
      (lower_hi (small hG hT) (by_ratio hr))
  rw [cross_unit]
  exact lower t.sp (t.rw.trans t.ws).le t.cs.le t.ws.le hG hR hc unit.le hh
    (t.VT.le.trans hT) (at_V t)

theorem weight_le (hx : val x ≤ t.X) (hX : t.X ≤ val X)
    (hG : t.s ≤ val G) (hR : t.r ≤ val R) (hc : val c ≤ t.c) (he : val e ≤ t.η) :
    val (weightD x X G R c e) ≤ t.weight t.X :=
  lower t.sp (t.rw.trans t.ws).le t.cs.le (t.ew.trans t.ws).le hG hR hc he hx hX (at_X t)

end SPR.N9.SingleRatio
end
