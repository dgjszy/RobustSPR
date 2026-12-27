import SPR.N9.Mirror.Transfer

/-!
# Reflection needs only two comparisons with the last secant
-/

namespace SPR.N9.Pivot

noncomputable section


open Ratio Mirror

variable {g : ℝ → ℝ} {a b u x y : ℝ}

theorem cross {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h : changeLog p q < changeLog r s) : q*r < s*p := by
  rw [← Real.log_lt_log_iff (mul_pos hq hr) (mul_pos hs hp),
    Real.log_mul hq.ne' hr.ne',Real.log_mul hs.ne' hp.ne']
  unfold changeLog at h
  linarith

/-- At least one earlier chord must have slope strictly above the last. -/
theorem not_ordered (ha : a < b) (hb : b < u) (hu : u < x) (hx : x < y)
    (ga : 0 < g a) (gb : 0 < g b) (gx : 0 < g x) (gy : 0 < g y)
    (he : -step a b u < changeLog (g a) (g b))
    (hl : changeLog (g x) (g y) < step x y a + step x y b - step x y u)
    (h₁ : Mirror.slope g a b ≤ Mirror.slope g x y)
    (h₂ : Mirror.slope g a x ≤ Mirror.slope g x y) : False := by
  let w := a+b-u
  have hw : w < a := by unfold w; linarith
  have ax := ha.trans (hb.trans hu)
  have hz := sub_pos.mpr (hw.trans ax)
  have hh : (u-a)*g a < (u-b)*g b := by
    rw [step,← neg_sub u a,← neg_sub u b,change_neg,
      show -changeLog (u-a) (u-b) = changeLog (u-b) (u-a) by unfold changeLog; ring] at he
    rw [mul_comm (u-b)]
    exact cross (sub_pos.mpr hb) (sub_pos.mpr (ha.trans hb)) ga gb he
  have hm : g a < (u-b) * Mirror.slope g a b := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr ha)).mp
    rw [mul_left_comm,slope_mul g ha]
    linarith only [hh]
  have hn := hm.trans_le (mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr hb).le)
  have ho := mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr ax).le
  rw [slope_mul g ax] at ho
  have ht : g x < (x-w) * Mirror.slope g x y := by unfold w; linarith only [hn,ho]
  have hj := mul_lt_mul_of_pos_left ht (sub_pos.mpr hx)
  rw [mul_left_comm,slope_mul g hx] at hj
  have hk : step x y w < changeLog (g x) (g y) :=
    change_lt hz (sub_pos.mpr ((hw.trans ax).trans hx)) gx gy (by linarith only [hj])
  linarith only [hk,hl,reflected ha hb hu hx (r := w) rfl]

end
end SPR.N9.Pivot

