import SPR.N9.SingleEnclosure.Refine

/-!
# Upper price at the first row after the fourth contact

The two independent bounds on q are combined before estimating
the mass, and q s is also bounded directly by b².
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof
variable {v : State} {t : Layout} {f : Early} {w : Fourth}

def qa (f : Early) (w : Fourth) := lo f.Q (divU (sqU w.B) f.g)
def allowance (f : Early) (w : Fourth) :=
  2 * scale + divD (2 * mulD (scale - qa f w) f.a) w.B + mulD f.a f.n

theorem qa_le (u : Laws t) (h : First f t) (hb : t.b ≤ val w.B) :
    t.q ≤ val (qa f w) := by
  refine upper_lo h.Q (le_trans ((le_div_iff₀ t.sp).mpr u.pressure.span.le) ?_)
  exact ratio_upper (sqH hb t.bp.le) h.g (positive_one h.gu)

theorem tighten (u : Laws t) (h : First f t) (hb : t.b ≤ val w.B) :
    t.q ≤ val (divU scale (allowance f w)) := by
  have hd : val (2 * mulD (scale - qa f w) f.a) ≤ 2 * (1 - t.q) * t.a := by
    rw [twice,mul_assoc]
    exact mul_le_mul_of_nonneg_left (prod_lower
      (diff_lower unit.le (qa_le u h hb) t.q1.le) h.a) (by norm_num)
  have hi : val (2 * scale) = 2 := by rw [twice,unit,mul_one]
  have hp : 0 < val (allowance f w) := by
    rw [allowance,sum,sum,hi]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by norm_num) (nn _)) (nn _)
  have hh := addL (addL hi.le (ratio_lower hd hb t.bp)) (prod_lower h.a h.n)
  refine le_trans ((le_div_iff₀ hp).mpr ?_) (div_upper _ hp)
  exact ((mul_le_mul_of_nonneg_left hh t.qp.le).trans u.pressure.cap.le).trans unit.ge

theorem new_Q (u : Laws t) (a : Fits v t) (h : First f t) :
    t.q ≤ val (fourth v f).Q := by
  have hb := (new_B u a h).le
  have hq := qa_le (w := fourth v f) u h hb
  have ht := tighten (w := fourth v f) u h hb
  exact upper_lo hq ht

theorem new_R (u : Laws t) (a : Fits v t) (h : First f t) :
    t.r ≤ val (fourth v f).R := by
  have hh := (q_mul t).symm.trans_le (mul_le_of_le_one_left t.qp.le t.aw.le)
  exact upper_lo ((hh.trans u.half.le).trans half_unit.ge) ((q_mul t).symm.trans_le
    (prod_upper h.A (new_Q u a h) t.qp.le))

theorem mass (u : Laws t) (a : Fits v t) (h : First f t) :
    t.μ ≤ val (fourth v f).mass := by
  have hh := new_B u a h
  have hu := upper_lo (prod_upper (new_Q u a h) h.G t.sp.le)
    (u.pressure.span.le.trans (sqH hh.le t.bp.le))
  have hm : t.μ = t.p * (t.q * t.s) / t.c := by
    rw [eq_div_iff t.cp.ne',SingleRatio.exchange]
    ring
  rw [hm]
  exact ratio_upper (prod_upper a.P hu (mul_pos t.qp t.sp).le) h.c h.cp

end SPR.N9.SingleEnclosure
end
