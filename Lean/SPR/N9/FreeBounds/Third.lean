import SPR.N9.FreeBounds.First
import SPR.N9.FreeCalc.Gaps

/-!
# Three independent distance bounds at the third odd root
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range}

theorem kappa (h : Fits v t) (r : First f t) :
    t.κ ≤ val (gaps v f).kap := by
  have he : t.κ ≤ t.K + t.a := by linarith only [t.k_eq,t.κ_eq,t.a_eq,t.iA]
  have hg : t.κ < 3 * ((1 - t.w) * t.Q) := by
    rw [sub_mul,one_mul,t.wQ]
    exact t.third
  have hm := prod_upper (diff_upper unit.ge r.w) h.Q t.Qp.le
  refine safe (upper_lo (he.trans (addU r.R r.A.le)) ?_) ?_
    (diff_lower unit.le r.D t.Do.le) t.κp.le
  · rw [times]
    norm_num only [Nat.cast_ofNat]
    exact hg.le.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  · rw [mul_comm, t.κK]
    exact r.R

theorem h_upper (h : Fits v t) (r : First f t) :
    t.H ≤ val (gaps v f).h := by
  have he := prod_upper (diff_upper unit.ge r.m) r.E t.Ep.le
  exact upper_lo (t.H_left.trans_le (addU r.E (t.D_a.le.trans r.A.le)))
    (t.H_right.trans_le (addU (kappa h r) he))

theorem lower_third (h : Fits v t) (r : First f t) :
    val (gaps v f).AA ≤ t.A := by
  have ht : 3 - 4 * t.w ≤ val (3 * scale - 4 * f.w) := by
    rw [Dyadic.sub,times,times]
    norm_num only [Nat.cast_ofNat,unit,mul_one]
    exact le_max_of_le_right (by linarith only [r.w])
  refine lower_hi (r.i.trans t.iA.le) (lower_hi
    (sub_clamp t.Ap.le unit.le (prod_upper ht h.Q t.Qp.le) t.lower_A.le) ?_)
  have hd : 1 - t.κ * t.D ≤ t.A := by linarith only [t.Dκ]
  exact sub_clamp t.Ap.le unit.le (prod_upper (kappa h r) r.D t.Dp.le) hd

theorem third_quarter (v : State) (r : First f t) :
    1 / 4 ≤ val (gaps v f).AA := by
  have hh : 1 / 4 ≤ val f.i := by
    rw [FreeCalc.Range.i,Dyadic.sub,unit]
    exact le_max_of_le_right (by linarith only [r.Au])
  exact hh.trans (hi_left _ _)


end SPR.N9.FreeBounds
end
