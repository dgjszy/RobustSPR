import SPR.N9.SingleEnclosure.Cutoff

/-!
# The common discount denominator in both fifth bids

One bound uses the supplement comparison. The other retains the
lower bound for u obtained before updating I.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof

variable {t : Layout} {v : State} {f : Early}

theorem supplement_le (a : Fits v t) (h : First f t) :
    t.offset / t.v ≤ val (divU (f.G - v.e) (2 * f.G)) := by
  have hh : t.offset / t.v ≤ t.supplement := by
    rw [div_le_iff₀ t.vp']
    exact t.limit.le.trans (mul_le_mul_of_nonneg_left t.uv.le t.supplement_pos.le)
  have hg := t.sp.trans_le h.G
  have hp : 0 < val (2 * f.G) := by rw [twice]; positivity
  refine hh.trans (le_trans ?_ (div_upper _ hp))
  rw [Layout.supplement,div_le_div_iff₀ (by have := t.sp; positivity) hp,twice]
  have he := diff_upper (le_refl (val f.G)) a.e
  have hu := mul_le_mul_of_nonneg_right he t.sp.le
  linarith only [hu,mul_nonneg (sub_nonneg.mpr h.G) t.ep.le]

theorem offset_rate (t : Layout) :
    t.offset / t.v ≤ (t.s - t.η) / (t.s - t.η + t.u) := by
  have hu := one_pos.trans t.up
  have hv := add_pos (sub_pos.mpr t.es) hu
  rw [div_le_div_iff₀ t.vp' hv]
  linarith only [offset_eq t,mul_pos (sub_pos.mpr t.es)
    (sub_pos.mpr ((sub_lt_self t.u t.ep).trans t.uv))]

def firstU (f : Early) := hi f.g (divD scale f.I)

theorem rate_le (a : Fits v t) (h : First f t) :
    t.offset / t.v ≤ val (divU (f.G - v.e) (f.G + firstU f - v.e)) := by
  have hd := sub_pos.mpr t.es
  have hr : val (firstU f) ≤ t.u :=
    lower_hi (h.g.trans t.su.le) (SingleRatio.inv_le (t.TI.le.trans h.I))
  have hb := sub_le_sub h.G a.e
  have hy := hd.trans_le hb
  have he : val (f.G + firstU f - v.e) = val f.G - val v.e + val (firstU f) := by
    rw [sub,sum,max_eq_right]
    · ring
    linarith only [hy,nn (firstU f)]
  have hp := (add_pos_of_pos_of_nonneg hy (nn (firstU f))).trans_eq he.symm
  refine (offset_rate t).trans (le_trans ?_ (div_upper _ hp))
  rw [div_le_div_iff₀ (add_pos hd (one_pos.trans t.up)) hp,he,sub f.G v.e,max_eq_right hy.le]
  linarith only [mul_le_mul_of_nonneg_left hr hd.le,
    mul_le_mul_of_nonneg_right hb (one_pos.trans t.up).le]

end SPR.N9.SingleEnclosure
end
