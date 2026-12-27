import SPR.N7.TwoExchangePrice

/-!
# The consequence of the ordinary cubic-width tail price

The lower even cubic has the same first, middle and last roots
at the two readings. The width comparison gives a strict bound
on the reciprocal of its last root.
-/

namespace SPR.N7

open Polynomial

private theorem sourceTriple_negative_div_cube (f j s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    -(sourceTriple f j s).eval t / t ^ 3 =
      (1 - f / t) * (1 - j / t) * (1 - s / t) := by
  rw [sourceTriple_eval]
  field_simp [ht]
  ring

private theorem one_sub_div_le {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hxy : x ≤ y) :
    1 - r / x ≤ 1 - r / y :=
  sub_le_sub_left (div_le_div_of_nonneg_left hr hx hxy) 1

/-- The same physical tail budget bounds the last source root after
the middle source root is compared to the later early contact. -/
theorem growth_tail_last_root_bound {f u j m s d r : ℝ}
    (hf : 0 < f) (hfu : f < u) (huj : u < j) (hjm : j < m) (hms : m < s)
    (hsd : s < d) (hdr : d < r)
    (hprice : -(sourceTriple f j s).eval r / r ^ 3 <
      -(sourceTriple f j s).eval u / u ^ 3) :
    1 / s < 1 / u + 1 / d - 1 / m := by
  have hu := hf.trans hfu
  have hj := hu.trans huj
  have hm := hj.trans hjm
  have hs := hm.trans hms
  have hd := hs.trans hsd
  have hr := hd.trans hdr
  have hud := huj.trans (hjm.trans (hms.trans hsd))
  have hstep (a : ℝ) (ha : 0 < a) (had : a < d) :
      0 < 1 - a / d ∧ 1 - a / d ≤ 1 - a / r :=
    ⟨sub_pos.mpr ((div_lt_one hd).mpr had), one_sub_div_le ha.le hd hdr.le⟩
  obtain ⟨hd₁, hd₁r⟩ := hstep f hf (hfu.trans hud)
  obtain ⟨hd₂, hd₂r⟩ := hstep j hj (hjm.trans (hms.trans hsd))
  obtain ⟨hd₃, hd₃r⟩ := hstep s hs hsd
  have hmono : (1 - f / d) * (1 - j / d) * (1 - s / d) ≤
      (1 - f / r) * (1 - j / r) * (1 - s / r) := by
    have hr₁ := hd₁.le.trans hd₁r
    have hr₂ := hd₂.le.trans hd₂r
    exact mul_le_mul (mul_le_mul hd₁r hd₂r hd₂.le hr₁) hd₃r hd₃.le (mul_nonneg hr₁ hr₂)
  rw [sourceTriple_negative_div_cube f j s hr.ne', sourceTriple_negative_div_cube f j s hu.ne'] at hprice
  have hdprice := hmono.trans_lt hprice
  have hpos : 0 < 1 - f / u := sub_pos.mpr ((div_lt_one hu).mpr hfu)
  have hfirst := one_sub_div_le hf.le hu hud.le
  have hleft := mul_le_mul_of_nonneg_right hfirst (mul_nonneg hd₂.le hd₃.le)
  have hpair : (1 - j / d) * (1 - s / d) < (j / u - 1) * (s / u - 1) := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    nlinarith only [hleft, hdprice]
  let U := 1 / u
  let D := 1 / d
  have hUD : 0 < U - D := sub_pos.mpr (one_div_lt_one_div_of_lt hu hud)
  have hfact : (j / u - 1) * (s / u - 1) - (1 - j / d) * (1 - s / d) =
      (U - D) * (j * s * (U + D) - (j + s)) := by
    unfold U D
    simp only [div_eq_mul_inv]
    ring
  have h := sub_pos.mpr hpair
  rw [hfact] at h
  have hpay := pos_of_mul_pos_right h hUD.le
  have hsum : 1 / j + 1 / s < U + D := by
    apply lt_of_mul_lt_mul_right _ (mul_nonneg hj.le hs.le)
    rw [show (1 / j + 1 / s) * (j * s) = j + s by field_simp [hj.ne', hs.ne']; ring]
    nlinarith only [hpay]
  have hjm' := one_div_lt_one_div_of_lt hj hjm
  unfold U D at hsum
  linarith only [hsum, hjm']

end SPR.N7
