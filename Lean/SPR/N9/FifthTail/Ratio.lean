import SPR.N9.Adjacent.Physical

/-!
# Strict change of the ratio of two quartic products

The two smaller roots are below the observation and the other
two above. Moving any of the four roots to the observation
increases the value ratio from the observation to a later point.
-/
namespace SPR.N9.FifthTail
noncomputable section

def block (a b c d t : ℝ) := (t - a) * (t - b) * (t - c) * (t - d)

variable {a b c d e f g h v q : ℝ}

theorem positive (ha : a < v) (hb : b < v) (hc : v < c) (hd : v < d) :
    0 < block a b c d v :=
  mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_neg.mpr hc))
    (sub_neg.mpr hd)

private theorem front (he : a < e) (hv : e < v) (hq : v < q) :
    (q - a) / (v - a) < (q - e) / (v - e) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (he.trans hv)) (sub_pos.mpr hv)]
  linear_combination mul_pos (sub_pos.mpr he) (sub_pos.mpr hq)

private theorem back (hg : g < c) (hv : v < g) (hq : c < q) :
    (q - c) / (c - v) < (q - g) / (g - v) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hv.trans hg)) (sub_pos.mpr hv)]
  linear_combination mul_pos (sub_pos.mpr hg) (sub_pos.mpr ((hv.trans hg).trans hq))

private theorem split (a b c d v q : ℝ) :
    block a b c d q / block a b c d v =
      (q - a) / (v - a) * ((q - b) / (v - b)) *
        ((q - c) / (c - v)) * ((q - d) / (d - v)) := by
  simp only [block, div_mul_div_comm, ← neg_sub v c, ← neg_sub v d, mul_neg, neg_mul, neg_neg]

/-- The mark locations bound the value ratio without the true gain. -/
theorem lift (ae : a < e) (ev : e < v) (bf : b < f) (fv : f < v)
    (vg : v < g) (gc : g < c) (cq : c < q)
    (vh : v < h) (hd : h < d) (dq : d < q) :
    block a b c d q / block a b c d v < block e f g h q / block e f g h v := by
  have vq := (vg.trans gc).trans cq
  have wb := div_pos (sub_pos.mpr ((bf.trans fv).trans vq)) (sub_pos.mpr (bf.trans fv))
  have wc := div_pos (sub_pos.mpr cq) (sub_pos.mpr (vg.trans gc))
  have wd := div_pos (sub_pos.mpr dq) (sub_pos.mpr (vh.trans hd))
  have he := div_pos (sub_pos.mpr (ev.trans vq)) (sub_pos.mpr ev)
  have hf := div_pos (sub_pos.mpr (fv.trans vq)) (sub_pos.mpr fv)
  have hg := div_pos (sub_pos.mpr (gc.trans cq)) (sub_pos.mpr vg)
  rw [split, split]
  have hab := mul_lt_mul (front ae ev vq) (front bf fv vq).le wb he.le
  have habc := mul_lt_mul hab (back gc vg cq).le wc (mul_pos he hf).le
  exact mul_lt_mul habc (back hd vh dq).le wd (mul_pos (mul_pos he hf) hg).le

end
end SPR.N9.FifthTail
