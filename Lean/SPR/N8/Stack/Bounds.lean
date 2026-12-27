import SPR.N8.Stack.Points

/-!
# The monotone bounds in the last two coordinates
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 exact_val val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem highM : Hi (mh b) F.m := by
  have hk := pow_le_one₀ F.kp.le F.kt.le (n := 2)
  exact h1.sub (((l1.sub h.ah F.at'.le).mul (l1.sub (h.kh.pow 2) hk)).div
    (h1.add h.highQ) (add_pos one_pos F.qp)) (sub_nonneg.mp h.hf.mpos.le)

theorem span : (mh b * (1 - (b 3).lo)).valid ((b 3).lo * (b 2).lo * (1 - mh b)) = false := by
  have hm : F.m ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr F.at'.le)
      (sub_nonneg.mpr (pow_le_one₀ F.kp.le F.kt.le))) (add_pos one_pos F.qp).le)
  exact (h.highM.mul (h1.sub h.dl h.hf.small.le)).reject
    ((h.dl.mul h.sl).mul (l1.sub h.highM hm)) h.hf.span

theorem highZ : Hi (zh b) F.z := h.dh.mul h.sh
theorem highY : Hi (yh b) F.y := h.dh.mul (h1.sub h.sl F.st.le)

theorem lowP : Lo (pl b) F.p :=
  h.kl.div (h1.add ((h1.sub h.kl F.kt.le).mul h.highZ))
    (add_pos one_pos (mul_pos (sub_pos.mpr F.kt) F.zp))

theorem highG : Hi (gh b) F.g :=
  ((h1.sub h.lowP F.pt.le).pow 2).sub
    ((h.lowP.pow 2).mul (l1.sub h.highY F.yt.le)) (sub_nonneg.mp h.hf.gp.le)

theorem positive : (gh b).valid 0 = false :=
  h.highG.reject (by simpa using Lo.nat 0) h.hf.gp

theorem limit : Hi (zh b / (1 - (b 3).hi * (1 - (b 2).hi))) (F.z / (1 - F.y)) := by
  let S := min 1 (val (b 2).hi)
  have he := exact_val (b 2).hi (h.pos 2 (by decide))
  have hs : F.s ≤ S := le_min F.st.le (above h.sh (h.pos 2 (by decide)))
  have ht : S ≤ 1 := min_le_left _ _
  have hp := F.sp.trans_le hs
  have hu := (mul_le_of_le_one_right F.dp.le (sub_le_self 1 hp.le)).trans_lt h.hf.small
  have ha : Hi (b 2).hi S := he.2.weaken hp.le (min_le_right _ _)
  have hv : Hi (1-(b 2).hi) (1-S) := by
    rw [show 1-S = max 0 (1-val (b 2).hi) by
      unfold S
      rcases le_total 1 (val (b 2).hi) with hj|hj
      · rw [min_eq_left hj,sub_self,max_eq_left (sub_nonpos.mpr hj)]
      · rw [min_eq_right hj,max_eq_right (sub_nonneg.mpr hj)]]
    exact h1.clip he.1
  have hm := (h.dh.mul ha).div (l1.sub (h.dh.mul hv) hu.le) (sub_pos.mpr hu)
  · apply hm.weaken (div_pos F.zp (sub_pos.mpr F.yt)).le
    rw [div_le_div_iff₀ (sub_pos.mpr F.yt) (sub_pos.mpr hu),Scale.z,Scale.y]
    linarith only [mul_nonneg (mul_nonneg F.dp.le (sub_nonneg.mpr hs)) (sub_pos.mpr h.hf.small).le]

end Inside

end Test

end
end SPR.N8.Stack
