import SPR.N9.SingleEnclosure.Early

/-!
# Cost carried into the fourth - contact comparison

The previous lower bound on D−X remains available. It combines
with XH exactly, not as a new independent loss parameter.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale SingleCalc Dyadic WindowProof
variable {v : State} {t : Layout} {f : Early}

theorem factor_pos (v : State) (f : Early) : 1 ≤ val (fourth v f).fac := by
  refine unit.ge.trans (Dyadic.le.mpr ?_)
  unfold SingleCalc.fourth
  dsimp only
  rw [mulD]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < scale)).mpr
    (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem d_le (a : Fits v t) : val v.d ≤ 1 - t.η :=
  diff_lower unit.le a.E t.ew.le

theorem loss (a : Fits v t) : val (mulD v.x v.h + v.extra) ≤ t.loss := by
  rw [Layout.loss,add_comm (t.D - t.X)]
  exact addL (prod_lower a.x a.h) a.extra

theorem factor_le (a : Fits v t) (h : First f t) :
    val (fourth v f).fac ≤ t.overhead := by
  have hp := diff_lower unit.le h.A t.aw.le
  have hq := sub_pos.mpr t.q1
  have hx := sub_pos.mpr t.X1
  have h₁ : (1 - t.r) / (1 - t.q) = 1 + (1 - t.a) * t.q / (1 - t.q) := by
    rw [← q_mul t]
    field_simp
    ring
  have h₂ : t.amplification 1 = 1 + (1 - t.a) * t.loss / (1 - t.X) := by
    rw [Layout.amplification,one_mul]
  rw [Layout.overhead,h₁,h₂]
  exact prod_lower
    (addL unit.le (ratio_lower (prod_lower hp a.q) (diff_upper unit.ge a.q) hq))
    (addL unit.le (ratio_lower (prod_lower hp (loss a)) (diff_upper unit.ge a.x) hx))

theorem bill_le (a : Fits v t) (h : First f t) :
    val (fourth v f).bill ≤ t.fee :=
  ratio_lower (prod_lower a.u (factor_le a h)) h.S t.sigp

end SPR.N9.SingleEnclosure
end
