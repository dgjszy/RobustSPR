import SPR.N9.SingleEnclosure.Offset

/-!
# Intersect the global estimate with the test at u = 2

The finite case split is exhaustive, including u = 2. Neither
branch is used for the unrestricted displacement estimate.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof

def allRange (v : State) (f : Early) (w : Fourth) :=
  limit v f w (kTop v f w) (nTop v f w) (f.G - v.e) 0 0 0

def cutRange (v : State) (f : Early) (w : Fourth) :=
  limit v f w (kTop v f w) (nTop v f w) (finite v f)
    (divD v.d (2 * scale + v.d)) (f.G - scale) (scale / 2)

def boundT (v : State) (f : Early) (w : Fourth) :=
  lo (top f) (lo (allRange v f w).T (cutRange v f w).T)

variable {t : Layout} {v : State} {f : Early} {w : Fourth}

theorem beyond (hu : 2 ≤ t.u) (h : First f t) :
    Caps (cutRange v f w) t := by
  constructor
  · have hh : SingleRatio.ratio t ≤ t.s - 1 := by
      unfold SingleRatio.ratio
      exact div_le_self (sub_pos.mpr t.ws).le (by linarith only [hu])
    exact (hh.trans (diff_upper h.G unit.le)).trans (hi_left _ _)
  exact ((one_div_le_one_div_of_le (by norm_num) hu).trans half_unit.ge).trans (hi_left _ _)

variable (u : Laws t) (a : Fits v t) (h : First f t) (b : Second w t)
include u a h b

theorem all_range : Caps (allRange v f w) t :=
  limit_caps u a h b (k_top u a h b) (n_top u a h b)
    ((offset_left t).trans (diff_upper h.G a.e)) (zero.le.trans t.rebate_pos.le) 0 0

theorem cut_range : Caps (cutRange v f w) t := by
  rcases le_total t.u 2 with hu|hu
  · refine limit_caps u a h b (k_top u a h b) (n_top u a h b) (offset_F a h hu) ?_ _ _
    rw [Layout.rebate,add_sub_assoc,add_comm t.u,add_comm (2 * scale)]
    exact lower_of_pair (d_le a) (hu.trans two_eq.ge) (one_pos.trans t.up).le
  exact beyond hu h

theorem bound_T : t.T ≤ val (boundT v f w) :=
  upper_lo (top_T h) (upper_lo (all_range u a h b).T (cut_range u a h b).T)

theorem bound_k : t.κ ≤ val (ceiling v f w).k := by
  have ht : val (boundT v f w) ≤ 1 := (left _ _).trans (top_one h)
  exact upper_lo (k_top u a h b) (SingleRatio.upper_k u.room (bound_T u a h b) ht (d_le a))

end SPR.N9.SingleEnclosure
end
