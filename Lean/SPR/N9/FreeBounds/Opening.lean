import SPR.N9.FreeBounds.Lengths

/-!
# Retaining the actual scale of the third odd root
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {v : State} {t : FreeUnit.Chart}

theorem D_tail (h : Fits v t) : t.D ≤ val (divU scale (scale + v.q)) := by
  have hp : 0 < val (scale + v.q) := by rw [sum,unit]; exact add_pos_of_pos_of_nonneg one_pos (nn _)
  refine le_trans ?_ (div_upper scale hp)
  rw [le_div_iff₀ hp,unit,sum,unit]
  exact (mul_le_mul_of_nonneg_left ((add_le_add_right h.q 1).trans_eq t.q_eq.symm)
    t.Dp.le).trans t.D_q.le

theorem D_room {w : ℕ} (hw : val w ≤ t.w) :
    t.D ≤ val (scale - divD w (3 * (scale - w))) := by
  have hp := mul_pos (by norm_num : (0:ℝ)<3) (sub_pos.mpr t.wo)
  have hh : 3 * (1 - t.w) ≤ val (3 * (scale - w)) := by
    rw [times]
    norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (diff_upper unit.ge hw) (by norm_num)
  have he := (ratio_lower hw hh hp).trans
    ((div_le_iff₀ hp).mpr (t.D_w.le.trans_eq (mul_comm _ _)))
  exact (le_sub_comm.mp he).trans (diff_upper unit.ge le_rfl)

theorem D_first {r A : ℕ} (hr : val r ≤ t.K) (ha : t.a ≤ val A) :
    t.D ≤ val (cap A (r + A)) := by
  apply guarded t.Do.le
  rw [sum]
  have he := mul_le_mul_of_nonneg_left hr t.Dp.le
  have hb := mul_le_mul_of_nonneg_left ha (sub_pos.mpr t.Do).le
  have hh := mul_lt_mul_of_pos_left t.D_a (sub_pos.mpr t.Do)
  have hi := congrArg (fun z => t.D * z) t.κK
  linarith only [he,hb,hh,hi]

theorem a_floor {r d : ℕ} (hr : val r ≤ t.K) (hd : val d ≤ t.D) :
    val (divD (mulD r d) (scale - d)) < t.a := by
  have hh := ratio_lower (prod_lower hr hd) (diff_upper unit.ge hd) (sub_pos.mpr t.Do)
  refine hh.trans_lt (lt_of_eq_of_lt ?_ t.D_a)
  rw [div_eq_iff (sub_pos.mpr t.Do).ne',← t.κK]
  ring


end SPR.N9.FreeBounds
end
