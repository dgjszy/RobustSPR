import SPR.N8.Twin.Inside

/-!
# Monotone bounds for the common scalar cost

The two possible signs of 1−2q are kept separately. The cost decreases
in its denominator, written as a sum of two inverse powers.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {R : Region} {b : Cell} (h : Inside R b)

include h

theorem floor : Lo (bottom b) R.d := by
  have hm := ((l3.div h4 (by norm_num)).add h.sl).weaken R.bottom.le
  have he : R.d = 1+R.s*max 0 (1-2*R.q)-R.s*max 0 (2*R.q-1) := by
    unfold Region.d
    rcases le_total 1 (2*R.q) with ht|ht
    · rw [max_eq_left (sub_nonpos.mpr ht),max_eq_right (sub_nonneg.mpr ht)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr ht),max_eq_left (sub_nonpos.mpr ht)]
      ring
  refine hm.best ?_
  have hn := R.dp.le
  rw [he] at hn ⊢
  exact (l1.add (h.sl.mul (l1.clip (h2.mul h.hiq)))).sub
    (h.sh.mul ((h2.mul h.hiq).clip l1)) (sub_nonneg.mp hn)

theorem denominator : Lo (slack b) (1 - 2 * R.s * R.q) :=
  ((l3.div h4 (by norm_num)).weaken R.low.le).best
    (l1.sub ((h2.mul h.sh).mul h.hiq) (sub_nonneg.mp R.np.le))

theorem bound {w : Fr} (hw : Hi w R.w) : Hi (cost b w) R.price := by
  have hs := h.sh.mul (h2.clip (((h.xl.pow 2).add h.lop).add h.vl))
  have he := hw.sub (h.sl.mul (l1.sub h.hiq R.ql.le)) R.wide'.le
  have ht := h1.sub (h.xl.pow 2) (pow_le_one₀ R.xp.le R.xl.le)
  have hc := (h5.div (h.floor.pow 3) (pow_pos R.dp 3)).add
    (hw.div (h.floor.pow 4) (pow_pos R.dp 4))
  exact hs.add ((((ht.mul (h.sh.pow 2)).mul (he.pow 2)).mul hc).div l2 (by norm_num))

theorem first_ok : first b = false := by
  have hv := h.vl.add h.loq
  have hw := (l1.add h.vl).add h.loq
  have h₁ := h2.div hv (add_pos R.vp R.qp)
  have h₂ := h4.div hw (add_pos (add_pos one_pos R.vp) R.qp)
  have h₃ := (h5.mul h.sh).div h.denominator R.np
  exact (h1.add ((h.xh.pow 2).mul ((h₁.add h₂).add h₃))).reject h.ul R.first

theorem second_ok {w j : Fr} (hw : Hi w R.w) (he : 0 < R.e)
    (hj : Hi j (1 / (1 + 2 * R.e / R.s))) : second b w j = false := by
  have h₁ := h2.div (h.vl.add h.loq) (add_pos R.vp R.qp)
  have h₂ := (h4.mul h.sh).div h.denominator R.np
  have h₃ := h.sl.div (hw.add (h.sh.mul h.hiq)) (add_pos R.wp (mul_pos R.sp R.qp))
  have h₄ : R.s/(R.w+R.s*R.q) ≤ 2/(R.v+R.q)+4*R.s/(1-2*R.s*R.q)+1/(1+2*R.e/R.s) := by
    have hs := (div_lt_one (add_pos R.wp (mul_pos R.sp R.qp))).mpr
      (R.sw.trans (lt_add_of_pos_right _ (mul_pos R.sp R.qp)))
    have hv : 1 ≤ 2/(R.v+R.q) :=
      (one_le_div (add_pos R.vp R.qp)).mpr (by linarith only [R.vl])
    linarith only [hs,hv,h₂.nn,hj.nn]
  have hk := ((h₁.add h₂).add hj).sub h₃ h₄
  exact (h1.add ((h.xh.pow 2).mul hk)).reject h.ul (R.deeper he).2.2

end Inside

end Test

end
end SPR.N8.Twin
