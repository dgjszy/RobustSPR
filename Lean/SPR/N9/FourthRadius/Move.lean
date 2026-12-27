import SPR.N9.FourthRadius.Bound
import SPR.N9.FourthRadius.Contact

/-!
# A lower bound for the fourth point using the radius at c

Each term is increasing after multiplication by the distance from c.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8

variable (C : Chart) {hs : C.row = 6} {L : Twin.Pair}

theorem minimum_speed (hu : C.Upper hs L) :
    1 / (C.w - C.c) - (2 / (C.w - C.a) + 2 / (C.w - C.b) + 1 / (C.d - C.w)) < C.localSpeed L := by
  have h₁ := C.fourth_station hu
  rw [← neg_sub C.m C.w, ← neg_sub C.d C.w, ← neg_sub C.j C.w] at h₁
  simp only [div_neg] at h₁
  have hw : 0 ≤ Middle.slope C.W C.w :=
    (C.width false).slope_nonneg (C.τp.trans C.τw)
  have hm := sub_pos.mpr C.wm
  have hj := (C.mγ hs).trans C.γj
  have ht := one_div_lt_one_div_of_lt hm (sub_lt_sub_right hj C.w)
  rw [← mul_one_div 2 (C.w - C.a), ← mul_one_div 2 (C.w - C.b)]
  linarith only [h₁, hw, ht, one_div_pos.mpr hm]

def tollAt (R t : ℝ) :=
  2 * ((t - C.c) / (t - C.a)) + 2 * ((t - C.c) / (t - C.b)) + (t - C.c) / (C.d - t) +
    2 * ((t - C.c) / (R + (t - C.c)))

theorem toll_w (hu : C.Upper hs L) (hl : (C.capture hs L).Live)
    {R : ℝ} (hr : 0 ≤ R) (hp : R ^ 2 ≤ L.val C.c) : 1 < C.tollAt R C.w := by
  have hb := sub_pos.mpr (C.bc.trans C.cw)
  have ha := sub_pos.mpr (C.ab.trans (C.bc.trans C.cw))
  have hd := sub_pos.mpr (C.ws.trans C.sd)
  have h := FourthRadius.transported C.cw (by positivity) (C.residual_w hu) hr hp
    (hl.square C.w) (C.minimum_speed hu)
  exact h.trans_eq (by unfold tollAt; ring)

private theorem step {p q x : ℝ} (hp : 0 < p) (hq : p < q) (hx : 0 ≤ x) :
    p / (x + p) ≤ q / (x + q) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hx hp)
    (add_pos_of_nonneg_of_pos hx (hp.trans hq))]
  linarith only [mul_nonneg (sub_pos.mpr hq).le hx]

theorem toll_next {R t : ℝ} (hr : 0 ≤ R) (hw : C.w < t) (ht : t < C.d) :
    C.tollAt R C.w < C.tollAt R t := by
  have h₀ := sub_pos.mpr C.cw
  have h₁ := sub_lt_sub_right hw C.c
  have ha := step h₀ h₁ (sub_nonneg.mpr (C.ab.trans C.bc).le)
  have hb := step h₀ h₁ (sub_nonneg.mpr C.bc.le)
  rw [add_comm, sub_add_sub_cancel] at ha
  rw [add_comm (C.c - C.a), sub_add_sub_cancel] at ha
  rw [add_comm, sub_add_sub_cancel] at hb
  rw [add_comm (C.c - C.b), sub_add_sub_cancel] at hb
  have hd : (C.w - C.c) / (C.d - C.w) < (t - C.c) / (C.d - t) := by
    have h := sub_pos.mpr ht
    rw [div_lt_div_iff₀ (sub_pos.mpr (hw.trans ht)) h]
    exact mul_lt_mul h₁ (sub_le_sub_left hw.le C.d) h (h₀.trans h₁).le
  have hh := step h₀ h₁ hr
  unfold tollAt
  linarith only [ha, hb, hd, hh]

end
end SPR.N9.Pole44.Chart
