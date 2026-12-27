import SPR.N9.SingleLate.Raised

/-!
# Joint bounds from the third mark and the opening charge
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout} {v : State} {f : Early} {p : Volume} {w : Fourth}

def riseD (v : State) (f : Early) (p : Volume) :=
  scale + divD (pre f.b v.x p.h) (compU f.b v.x)

theorem rise_le (a : Fits v t) (h : First f t) (b : Late p t) :
    val (riseD v f p) ≤ t.rise := by
  have he : t.rise = 1 + t.b * t.X * t.H / (1 - t.b * t.X) := by
    have hx := t.xp
    have hb := sub_pos.mpr t.bx
    have hr : t.b * t.X < 1 := (mul_lt_mul_of_pos_right t.bc t.Xp).trans (SingleRatio.cX t)
    rw [Layout.rise]
    congr 1
    rw [div_mul_eq_mul_div,div_eq_div_iff hb.ne' (sub_pos.mpr hr).ne',Layout.X]
    field_simp
  have hp := (mul_lt_mul_of_pos_right t.bc t.Xp).trans (SingleRatio.cX t)
  rw [he]
  exact addL unit.le (ratio_lower (prod_lower (prod_lower h.b a.x) b.h)
    (diff_upper unit.ge (prod_lower h.b a.x)) (sub_pos.mpr hp))

theorem early_gap (h : First f t) (e : Second w t) :
    val (scale - lo w.Q (WindowCalc.cap w.R f.b)) ≤ (t.b - t.r) / t.b := by
  have hp := (div_lt_one t.bp).mpr t.rb
  have hq : t.r / t.b ≤ t.q := by
    rw [div_le_iff₀ t.bp,mul_comm]
    exact (q_mul t).symm.trans_le (mul_le_mul_of_nonneg_right t.ab.le t.qp.le)
  have hc := capped hp.le e.R h.b t.bp t.rp.le
  rw [sub_div,div_self t.bp.ne']
  exact diff_lower unit.le (upper_lo (hq.trans e.Q) hc) hp.le

theorem distance (h : First f t) :
    val (sqD (rootD (f.g - f.C) + rootD (scale - f.C))) ≤
      (Real.sqrt (t.s - t.c) + Real.sqrt (1 - t.c))^2 :=
  sqL (addL (rootL (diff_lower h.g h.C t.cs.le)) (rootL (diff_lower unit.le h.C t.cw.le)))

theorem price_I (u : Laws t) (a : Fits v t) (h : First f t)
    (e : Second w t) (b : Late p t) :
    t.I * val (charges v f w p).price < t.μ := by
  have hh := prod_lower (prod_lower (distance h) (early_gap h e)) (rise_le a h b)
  have hm : val (charges v f w p).price < t.μ * t.i := by
    exact hh.trans_lt (by linarith only [u.outer.first_charge])
  rw [Layout.I,one_div,mul_comm,← div_eq_mul_inv]
  exact (div_lt_iff₀ (one_pos.trans t.wi)).mpr hm

end SPR.N9.SingleLate
end
