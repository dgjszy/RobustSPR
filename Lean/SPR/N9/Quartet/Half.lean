import SPR.N9.Quartet.Span
import SPR.N9.Quartet.Pair

/-!
# A single half-distance test removes the remote-pole subdivision
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)

open Plot

include F

theorem start_rate :
    rate L * (1 + (L.p - L.v) * I.cost) + I.q < I.cost := by
  have hb : rate L + 1 / (I.Z - L.v) < I.slope L.v :=
    (add_lt_add_left F.early_rate _).trans I.entry
  have hh : I.q < 1 / (I.Z - L.v) * (1 + (L.p - L.v) * I.cost) := by
    rw [←convert_pole I.pZ]
    change I.q < I.q / (1 + (L.p - L.v) * I.q) * (1 + (L.p - L.v) * I.cost)
    rw [div_mul_eq_mul_div,lt_div_iff₀
      (add_pos zero_lt_one (mul_pos (sub_pos.mpr L.vp) I.qp))]
    exact mul_lt_mul_of_pos_left (add_lt_add_right
      (mul_lt_mul_of_pos_left I.pair.main (sub_pos.mpr L.vp)) _) I.qp
  linarith only [hh,(mul_lt_mul_of_pos_right hb I.increase_ratio).trans I.front]

theorem half (h : L.m * L.y ≤ 2 * L.p * (L.m - L.y)) : 2 * I.q + 1 / L.p < I.cost := by
  have hg : 1 < 2 * (L.p - L.v) * rate L := by
    rw [rate,←mul_div_assoc,one_lt_div (mul_pos L.ypos (sub_pos.mpr L.vm))]
    apply lt_of_mul_lt_mul_left _ L.mpos.le
    have hh : L.p * (L.m - L.v) < L.m * (L.p - L.v) := by
      linarith only [mul_pos L.vpos (sub_pos.mpr L.mp)]
    linarith only [mul_le_mul_of_nonneg_right h (sub_pos.mpr L.vm).le,
      mul_lt_mul_of_pos_right hh (sub_pos.mpr L.ym)]
  have hp : 1 / L.p < 2 * rate L := by
    rw [div_lt_iff₀ L.pp]
    linarith only [hg,mul_pos L.vpos (rate_pos L)]
  linarith only [hp,F.start_rate,mul_lt_mul_of_pos_right hg I.cost_pos]

omit F in
theorem simple : 2 / (L.p - L.y) < 2 * I.e := by
  rw [Plot.e, show (2:ℝ) / (L.p - L.y) = 2 * (1 / (L.p - L.y)) by ring]
  exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (sub_pos.mpr I.Ωp)
    (sub_lt_sub_left I.yΩ L.p)) (by norm_num)

theorem small_m (hc : 2 * I.q ≤ I.cost) (hm : L.m ≤ 2) :
    1 + 1 / L.p < 2 * I.e + I.cost - 2 * I.q := by
  have ht := simple (I := I)
  rcases lt_or_ge (1 + 1 / L.p) (2 * I.e) with h|h
  · linarith only [hc,h]
  have he := ht.trans_le h
  have hp := L.pp
  have hy := sub_pos.mpr L.yp
  field_simp at he
  have hj : L.m * L.y ≤ 2 * L.p * (L.m - L.y) := by
    linarith only [he,mul_le_mul_of_nonneg_right hm L.ypos.le,
      congrArg (fun z ↦ L.p * z) L.step]
  have hw : L.p - L.y < 2 := by linarith only [F.third,L.step,hm]
  linarith only [F.half hj,ht, (one_lt_div hy).mpr hw]

theorem large_m (hc : 2 * I.q ≤ I.cost) (hm : 2 ≤ L.m) :
    4 / L.p < 2 * I.e + I.cost - 2 * I.q := by
  have ht := simple (I := I)
  rcases lt_or_ge (4 / L.p) (2 * I.e) with h|h
  · linarith only [hc,h]
  have hp := L.pp
  have hy := sub_pos.mpr L.yp
  have he := (div_lt_div_iff₀ hy hp).mp (ht.trans_le h)
  have hj : L.m * L.y ≤ 2 * L.p * (L.m - L.y) := by
    have hh : 2 * L.y < L.p := by linarith only [he]
    linarith only [mul_lt_mul_of_pos_right hh (add_pos L.mpos (add_pos hp hp)),
      mul_le_mul_of_nonneg_left (show 2 * L.p ≤ 3 * L.m by linarith only [L.step,hm]) hp.le]
  have hk : 3 / L.p < 2 / (L.p - L.y) := by
    rw [div_lt_div_iff₀ hp hy]
    linarith only [F.third,L.step,hm]
  linarith only [F.half hj,ht,hk,show 4 / L.p = 3 / L.p + 1 / L.p by ring]
end Shape

end
end SPR.N9.Quartet

