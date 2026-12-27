import SPR.N8.Bridge115.Data

/-!
# The interpolating line has strictly positive slope
-/

namespace SPR.N8.Bridge115

noncomputable section

open Polynomial Five

namespace Data

variable (D : Data)

private theorem fourth_sign {f : ℝ → ℝ} {c : ℝ} (hf : Form 4 c f)
    (ht : 0 ≤ f D.τ) (ha : f D.a < 0) (hb : 0 < f D.b)
    (hx : f D.x < 0) (hm : 0 < f D.m) :
    0 < c ∧ ∀ t, D.m ≤ t → 0 < f t := by
  obtain ⟨i, hi, hi'⟩ := intermediate_value_Icc' D.τa.le hf.continuous.continuousOn
    (show 0 ∈ Set.Icc (f D.a) (f D.τ) from ⟨ha.le, ht⟩)
  have ia := hi.2.lt_of_ne (by intro h; rw [h] at hi'; exact ha.ne hi')
  obtain ⟨j, aj, jb, hj⟩ := hf.root D.ab ha hb
  obtain ⟨k, bk, kx, hk⟩ := hf.down D.bx hb hx
  obtain ⟨l, xl, lm, hl⟩ := hf.root D.xm hx hm
  have ij := ia.trans aj
  have jk := jb.trans bk
  have kl := kx.trans xl
  obtain ⟨_, ⟨P, hd, rfl, hp⟩, h⟩ := Form.four (n := 0) hf hi' hj hk hl ij jk kl
  have he (t : ℝ) : f t = (t-i)*(t-j)*((t-k)*(t-l)) * P.coeff 0 := by
    rw [h, hp, eval_eq_sum_range' (show P.natDegree < 1 by omega)]
    simp
  have hh (t : ℝ) (ht : D.m ≤ t) : 0 < (t-i)*(t-j)*((t-k)*(t-l)) := by
    have hu := lm.trans_le ht
    have hv := kl.trans hu
    have hw := jk.trans hv
    exact mul_pos (mul_pos (sub_pos.mpr (ij.trans hw)) (sub_pos.mpr hw))
      (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hu))
  rw [he] at hm
  have hc := pos_of_mul_pos_right hm (hh _ le_rfl).le
  exact ⟨hc, fun t h => (he t).symm ▸ mul_pos (hh _ h) hc⟩

theorem excess : 1 < D.u ∧ ∀ t, D.m ≤ t → D.F t < D.R t := by
  have hf := D.R_form.sub D.upper
  have hs := D.fourth_sign hf (by rw [D.at_start]; exact sub_nonneg.mpr D.first)
    (by simp [R, U, D.second]) (by simp [R, U, D.third])
    (by rw [D.at_fourth]; exact sub_neg.mpr D.fourth) (by simp [R, U, D.fifth])
  exact ⟨sub_pos.mp hs.1, fun t ht => sub_pos.mp (hs.2 _ ht)⟩

def θ := D.τ - D.ratio D.τ / D.u

theorem cut_pos : 0 < D.u-D.w := sub_pos.mpr (D.w1.trans D.excess.1)

theorem up : 0 < D.u := zero_lt_one.trans D.excess.1

theorem line (t : ℝ) : D.A t = D.u * (t - D.θ) := by
  rw [A, θ, sub_sub_eq_add_sub, add_sub_right_comm, mul_add, mul_div_cancel₀ _ D.up.ne']

theorem xθ : D.x < D.θ := by
  have ha : D.A D.x < 0 := by
    rw [D.Ax]
    exact div_neg_of_pos_of_neg (D.wide _ D.τx.le) D.Ux
  rw [D.line] at ha
  exact sub_neg.mp (neg_of_mul_neg_right ha D.up.le)

end Data

end
end SPR.N8.Bridge115
