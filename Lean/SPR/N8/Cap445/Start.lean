import SPR.N8.Cap445.Length

/-!
# The first symmetric factor decreases with the starting pole
-/

namespace SPR.N8.Cap445

noncomputable section

/-- Extract the dependence on the starting pole at fixed symmetric sum. -/
def part (z a x : ℝ) := (1 + z*x) / (a+x)
def splitAt (z s d l q : ℝ) := part z q d * part z l (G s d)

private theorem step {z a x y : ℝ} (hz : 0 ≤ z) (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    part z a x / part z a y = 1 + (y-x) * (1-a*z) / ((a+x)*(1+z*y)) := by
  unfold part
  field_simp
  ring

private theorem positive {z a x : ℝ} (hz : 0 ≤ z) (ha : 0 < a) (hx : 0 ≤ x) :
    0 < part z a x := div_pos (by positivity) (by positivity)

namespace Box

variable {z s t d l : ℝ} (h : Box z s t d l)
include h

theorem split_mono {u : ℝ} (hu : 0 ≤ u) (hd : u ≤ d) :
    splitAt z s d l (2*l/(1+l)) ≤ splitAt z s u l (2*l/(1+l)) := by
  let q := 2*l/(1+l)
  have hp := h.lp
  have h₁ := h.l1
  have hs := h.sp
  have hz := h.zp
  have hc := h.z1
  have hg := h.gp
  have hq : 0 < q := by unfold q; positivity
  have hh : G s d ≤ G s u := by unfold G; linarith only [hd]
  have hk := hg.trans_le hh
  have hy := h.dp
  have he : q*(1+l) = 2*l := div_mul_cancel₀ _ (by positivity)
  have hb : (1+l)*(q+u) ≤ l+G s d := by
    unfold G
    linarith only [he, h.ds, h₁, hd, hs, mul_le_of_le_one_left hu h₁]
  have hn : 1-l*z ≤ (1-q*z)*(1+l) := by
    linarith only [congrArg (fun t => t*z) he, mul_le_of_le_one_right hp.le hc.le]
  have ho := sub_pos.mpr ((mul_le_of_le_one_left hz h₁).trans_lt hc)
  have hm := pos_of_mul_pos_left (ho.trans_le hn) (by positivity)
  have hr : part z l (G s d) / part z l (G s u) ≤ part z q u / part z q d := by
    rw [step hz hp hg.le hk.le, step hz hq hu hy,
      show G s u - G s d = d - u by unfold G; ring]
    apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : 1 + z * d ≤ 1 + z * G s u := by
      gcongr
      unfold G
      linarith only [hd, h.ds, hs]
    calc
      _ = (d-u)*((1-l*z)*(q+u))*(1+z*d) := by ring
      _ ≤ (d-u)*((1-q*z)*(l+G s d))*(1+z*G s u) := by
        have hf : (1-l*z)*(q+u) ≤ (1-q*z)*(l+G s d) := by
          refine (mul_le_mul_of_nonneg_right hn (add_pos_of_pos_of_nonneg hq hu).le).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hb hm.le
        gcongr
      _ = _ := by ring
  rw [div_le_div_iff₀ (positive hz hp hk.le) (positive hz hq hy)] at hr
  unfold splitAt
  rw [mul_comm (part z _ d)]
  exact hr

theorem factor {u : ℝ} (hu : 0 ≤ u) :
    original z s t u l =
      (2*l/(1+l)) * (1-z) * pair s t l / ((1-l) * base s t z) *
        splitAt z s u l (2*l/(1+l)) := by
  have hp := h.lp
  have hq : 2*l+(1+l)*u = (1+l)*(2*l/(1+l)+u) := by field_simp
  unfold original splitAt part
  have he : l+(1+l)*u/2 = (1+l)*(2*l/(1+l)+u)/2 := by linarith only [hq]
  rw [he]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem start_mono {u : ℝ} (hu : 0 ≤ u) (hd : u ≤ d) :
    original z s t d l ≤ original z s t u l := by
  have ht := h.pp
  have hz := sub_pos.mpr h.z1
  have hp := h.lp
  have hb := h.bp
  have hh := sub_nonneg.mpr h.l1
  rw [h.factor h.dp, h.factor hu]
  exact mul_le_mul_of_nonneg_left (h.split_mono hu hd) (by positivity)

end Box

end
end SPR.N8.Cap445
