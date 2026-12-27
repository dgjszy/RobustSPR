import SPR.N9.FreeCells.Early
import SPR.N9.FreeCells.Third

/-!
# Both upper bounds for the sum of the head lengths
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem early_lower (h : Fits v t) (r : First f t) (u : Second p t) :
    val (hi v.x ((scale - divU p.Beta f.i) / 2)) ≤ early t := by
  have ht : t.β / t.i ≤ 1 := (div_le_one t.ip).mpr
    (by linarith only [t.βξ,t.ξp])
  have hh := diff_lower unit.le (ratio_upper u.Beta r.i r.ip) ht
  refine lower_hi (h.x.trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  refine (cut_down 2 _).trans ?_
  norm_num only [Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem early_upper (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    t.η + t.u ≤ val (FreeCalc.head v f p a).et := by
  have hp := add_pos t.ηp t.up
  have ht := lower_hi h.total (b.risk.trans t.risk_lt.le)
  have hn := safe h.et (t.eta_total.le.trans b.rho) ht hp.le
  have hd := prod_lower (prod_lower (diff_lower unit.le r.W t.wo.le)
    (addL (addL (addL unit.le (le_refl (val v.Q))) (le_refl (val f.E))) (le_refl (val f.A)))) (early_lower h r u)
  have he := prod_upper (prod_upper u.B (le_refl (val f.E)) (nn f.E)) b.T t.tp.le
  have hs := prod_upper he (addU le_rfl le_rfl) (add_nonneg (nn v.Q) (nn f.A))
  exact safe hn ((early_joint h r).trans
    (prod_upper hs (t.q_eq.trans_le (addU unit.ge h.Q)) t.qp.le)) hd hp.le


end SPR.N9.FreeCells
end
