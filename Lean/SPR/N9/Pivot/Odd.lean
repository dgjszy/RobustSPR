import SPR.N9.Pivot.Fifth

/-!
# Odd anchors with a nonconstant amplitude and the true high root
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central

namespace Fifth

variable {L : Layout} {S p : ℝ[X]} {K m Z o : ℝ} (h : Fifth L S p K m Z o)
local notation "G" => read p L.N L.n

include h


variable {t : ℝ}

omit h in
private theorem log_factor {r s : ℝ} (hr : r ≠ t) (hs : s ≠ t) :
    Real.log ((r-t)*(s-t)) = Real.log (t-r)+Real.log (t-s) := by
  rw [Real.log_mul (sub_ne_zero.mpr hr) (sub_ne_zero.mpr hs),
    ← neg_sub t r,← neg_sub t s,Real.log_neg_eq_log,Real.log_neg_eq_log]

omit h in
private theorem sum_three {a b c : ℝ} (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t) :
    Real.log ((a-t)*(b-t)*(c-t)) =
      Real.log (t-a)+Real.log (t-b)+Real.log (t-c) := by
  rw [Real.log_mul (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))
    (sub_ne_zero.mpr hc),log_factor ha hb,← neg_sub t c,Real.log_neg_eq_log]

theorem odd_log (ht : 0 < t) (hs : t ≤ L.s) (hc : L.c ≠ t) (hi : L.ξ ≠ t)
    (he : S.eval t = m * (Z - t) * (o - t) * oddProduct L t) :
    Real.log (S.eval t) =
      Real.log m + Real.log (t-Z) + Real.log (t-o) +
        (Real.log t + (Real.log (t-L.c)+Real.log (t-L.d)+Real.log (t-L.j)) +
          (Real.log (t-L.ξ)+Real.log (t-L.β)+Real.log (t-L.N))) := by
  have hd := hs.trans_lt L.sd
  have hj := hd.trans (L.dx.trans (L.xy.trans (L.yh.trans L.hj)))
  have hβ := hs.trans_lt (L.su.trans (L.ui.trans L.iβ))
  have hN := hd.trans L.dN
  have ho := hN.trans (L.Nn.trans h.no)
  have hz := hd.trans h.dz
  have ha := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hd.ne'))
    (sub_ne_zero.mpr hj.ne')
  have hb := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hβ.ne'))
    (sub_ne_zero.mpr hN.ne')
  have hz' := (sub_pos.mpr hz).ne'
  have ho' := (sub_pos.mpr ho).ne'
  rw [he,oddProduct,
    Real.log_mul (mul_ne_zero (mul_ne_zero h.mp.ne' hz') ho')
      (mul_ne_zero (mul_ne_zero ht.ne' ha) hb),
    Real.log_mul (mul_ne_zero h.mp.ne' hz') ho',Real.log_mul h.mp.ne' hz',
    Real.log_mul (mul_ne_zero ht.ne' ha) hb,Real.log_mul ht.ne' ha,
    sum_three hc hd.ne' hj.ne',sum_three hi hβ.ne' hN.ne',
    ← neg_sub t Z,← neg_sub t o,Real.log_neg_eq_log,Real.log_neg_eq_log]

theorem pos_e : 0 < S.eval L.e := by
  have hd := L.ed.trans (L.dx.trans (L.xy.trans (L.yh.trans L.hj)))
  have hξ := L.ea.trans L.aξ
  have hβ := (eu L).trans (L.ui.trans L.iβ)
  have hN := L.ed.trans L.dN
  rw [h.toValues.at_e,oddProduct]
  exact mul_pos (mul_pos (mul_pos h.mp (sub_pos.mpr (L.ed.trans h.dz)))
    (sub_pos.mpr (hN.trans (L.Nn.trans h.no))))
    (mul_pos (mul_pos L.ep (mul_pos (mul_pos (sub_pos.mpr L.ec) (sub_pos.mpr L.ed))
      (sub_pos.mpr hd))) (mul_pos (mul_pos (sub_pos.mpr hξ) (sub_pos.mpr hβ)) (sub_pos.mpr hN)))

theorem pos_s : 0 < S.eval L.s := by
  have hj := L.sd.trans (L.dx.trans (L.xy.trans (L.yh.trans L.hj)))
  have hξ := L.ξb.trans L.bs
  have hβ := L.su.trans (L.ui.trans L.iβ)
  have hN := L.sd.trans L.dN
  have hc := L.ca.trans (L.ab.trans L.bs)
  rw [h.toValues.at_s,oddProduct]
  exact mul_pos (mul_pos (mul_pos h.mp (sub_pos.mpr (L.sd.trans h.dz)))
    (sub_pos.mpr (hN.trans (L.Nn.trans h.no))))
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg L.sp
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hc)
        (sub_pos.mpr L.sd)) (sub_pos.mpr hj)))
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hξ)
        (sub_pos.mpr hβ)) (sub_pos.mpr hN)))

end Fifth

end
end SPR.N9.Pivot

