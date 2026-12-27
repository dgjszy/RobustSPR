import SPR.N9.SingleEnclosure.Fourth

/-!
# Initial bounds on the three odd poles for the ceiling step
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof
variable {t : Layout} {v : State} {f : Early} {w : Fourth}

def top (f : Early) := lo f.I (divU scale f.g)

def kTop (v : State) (f : Early) (w : Fourth) :=
  lo (lo scale (mulU f.X (scale - v.K)))
    (lo (divU w.tau (w.tau + v.d)) (divU scale (bend (top f) v.d)))

def nTop (v : State) (f : Early) (w : Fourth) := lo (kTop v f w) (mulU f.X (scale - v.m))

theorem top_T (h : First f t) : t.T ≤ val (top f) :=
  upper_lo (t.TI.le.trans h.I) (div_one (h.g.trans t.su.le) (positive_one h.gu))

theorem top_one (h : First f t) : val (top f) ≤ 1 := (left _ _).trans h.Iu

theorem tau_k (a : Fits v t) (b : Second w t) :
    t.κ ≤ val (divU w.tau (w.tau + v.d)) := by
  have hp : 0 < val (w.tau + v.d) := by
    rw [sum]
    exact add_pos_of_pos_of_nonneg b.tp (nn _)
  refine le_trans ((le_div_iff₀ hp).mpr ?_) (div_upper _ hp)
  have hh := b.tau
  rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (κ1 t))] at hh
  rw [sum]
  linarith only [hh,mul_le_mul_of_nonneg_left (d_le a) t.kp.le]

theorem k_top (u : Laws t) (a : Fits v t) (h : First f t) (b : Second w t) :
    t.κ ≤ val (kTop v f w) := by
  have hh := prod_upper h.X (diff_upper unit.ge a.K) (sub_pos.mpr (K1 t)).le
  rw [κ_eq] at hh
  exact upper_lo (upper_lo ((κ1 t).le.trans unit.ge) hh) (upper_lo (tau_k a b)
    (SingleRatio.upper_k u.room (top_T h) (top_one h) (d_le a)))

theorem n_top (u : Laws t) (a : Fits v t) (h : First f t) (b : Second w t) :
    t.N ≤ val (nTop v f w) := by
  have hh := prod_upper h.X (diff_upper unit.ge a.m) (sub_pos.mpr t.M1).le
  rw [N_eq] at hh
  exact upper_lo (t.nk.le.trans (k_top u a h b)) hh

end SPR.N9.SingleEnclosure
end
