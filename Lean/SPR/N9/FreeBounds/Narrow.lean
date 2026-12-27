import SPR.N9.FreeBounds.Rules
import SPR.N9.FreeCalc.Range

/-!
# Bounds on T and m from the last reflection, the first loss and the height
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {v : State} {t : FreeUnit.Chart}

theorem t_upper (h : Fits v t) : t.T ≤ val (narrow v).T := by
  have hw : t.T * t.m ≤ val three := by
    rw [← t.w_eq,three_eq]
    linarith only [t.w_limit]
  exact upper_lo (upper_lo h.T (t.ts.le.trans h.S)) (bounded t.to_one.le t.tp.le hw h.m)

theorem m_upper (h : Fits v t) : t.m ≤ val (narrow v).M := by
  have hb : t.m ≤ 1 - t.b := by linarith only [t.mb,t.Co]
  have hw : t.m * t.T ≤ val three := by
    rw [mul_comm,← t.w_eq,three_eq]
    linarith only [t.w_limit]
  exact upper_lo (upper_lo h.M (hb.trans (diff_upper unit.ge h.b)))
    (bounded t.mo.le t.mp.le hw h.t0)

theorem short_Q (h : Fits v t) :
    val (divD (v.q - 5 * scale) (6 * scale + 12 * v.q)) ≤ t.T := by
  have hh : val v.q - 5 ≤ t.T * (6 + 12 * val v.q) := by
    apply le_of_mul_le_mul_right _ (show 0 < 6 + 12 * t.Q by linarith only [t.Qp])
    have hb : 0 < 6 + 12 * val v.q := by linarith only [nn v.q]
    linarith only [mul_lt_mul_of_pos_right t.short_T hb,h.q]
  apply down t.tp.le
  refine clip (mul_nonneg t.tp.le (nn _)) ?_
  norm_num only [sum,times,unit,Nat.cast_ofNat,mul_one]
  exact hh

theorem short_p (h : Fits v t) :
    val (divD (mulD v.s v.q) (scale + 2 * v.q)) ≤ t.T := by
  apply down t.tp.le
  rw [sum,unit,twice]
  have hp := mul_lt_mul_of_pos_right t.short_S
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num : (0:ℝ)≤2) (nn v.q)))
  refine (prod_lower h.s (le_refl (val v.q))).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < 1 + 2 * t.Q by linarith only [t.Qp])
  linarith only [hp,mul_le_mul_of_nonneg_left h.q t.sp.le]

theorem t_lower (h : Fits v t) : val (narrow v).t ≤ t.T :=
  lower_hi (lower_hi h.t0
    (down t.tp.le ((h.a.trans t.head).le.trans
      (mul_le_mul_of_nonneg_left (m_upper h) t.tp.le)))) (lower_hi (short_Q h) (short_p h))

theorem m_lower (h : Fits v t) : val (narrow v).m ≤ t.m := by
  refine lower_hi h.m (down t.mp.le ?_)
  rw [mul_comm]
  exact (h.a.trans t.head).le.trans (mul_le_mul_of_nonneg_right (t_upper h) t.mp.le)


end SPR.N9.FreeBounds
end
