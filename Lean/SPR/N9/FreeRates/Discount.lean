import SPR.N9.FreeCells.Fourth
import SPR.N9.FreeCalc.Prices

/-!
# Two ways of paying for the same even displacement
-/

noncomputable section
namespace SPR.N9.FreeRates
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}

def charge (v : State) (f : FreeCalc.Range) (p : Gaps) (a : Axes) :=
  lo (mulU (mulU p.B a.T) (scale + divU p.G (scale + v.q)))
    (mulU p.B a.T + post (scale - f.m - v.b) f.E (scale - f.w))

theorem share_upper (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    t.share ≤ val (charge v f p a) := by
  have ht := prod_upper u.B b.T t.tp.le
  have hq := (addL unit.le h.q).trans_eq t.q_eq.symm
  have hh := addU unit.ge (ratio_upper u.G hq (plus_pos _))
  refine upper_lo (t.share_early.le.trans (prod_upper ht hh
    (add_pos one_pos (div_pos t.G_pos t.qp)).le)) (t.share_late.le.trans (addU ht ?_))
  exact prod_upper (prod_upper (diff_upper (diff_upper unit.ge r.m) h.b) r.E t.Ep.le)
    (diff_upper unit.ge r.w) (sub_nonneg.mpr t.wo.le)

theorem discount (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) :
    val (hi (divD (scale - divU j.X (scale + v.q)) (scale + charge v f p a))
      (divD v.q (scale + v.q))) ≤
    max (t.Q / t.q) ((1 - t.ξ / t.q) / (1 + t.share)) := by
  have hq := (addL unit.le h.q).trans_eq t.q_eq.symm
  have hx := t.ξπ.trans (t.πi.trans (t.io.trans (t.ko.trans (t.kn.trans t.nq))))
  have hh := diff_lower unit.le (ratio_upper d.X hq (plus_pos _))
    ((div_le_one t.qp).mpr hx.le)
  refine lower_hi ((ratio_lower hh (addU unit.ge (share_upper h r u b))
    (add_pos one_pos t.share_pos)).trans (le_max_right _ _))
    (le_trans ?_ (le_max_left _ _))
  rw [t.q_eq]
  refine (ratio_lower le_rfl (addU unit.ge le_rfl)
    (add_pos_of_pos_of_nonneg one_pos (nn v.q))).trans (upfrac h.q (nn _) one_pos)

theorem nu_ratio (h : Fits v t) (d : Fourth j t) :
    t.ν * t.Q / t.q ≤ val (divU (mulU j.nu v.Q) (scale + v.Q)) := by
  rw [t.q_eq,mul_div_assoc]
  have he := mul_le_mul_of_nonneg_left (upfrac h.Q t.Qp.le one_pos) t.νp.le
  refine he.trans ?_
  rw [← mul_div_assoc]
  exact ratio_upper (prod_upper d.nu le_rfl (nn _)) (addL unit.le le_rfl) (plus_pos _)


end SPR.N9.FreeRates
end
