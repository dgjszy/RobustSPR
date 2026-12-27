import SPR.N9.SingleEnclosure.Surcharge

/-!
# Compare the full ratio at the test point before rounding

The numerator and denominator share X. Their separate upper and lower
envelopes in X need not meet the bound on the quotient.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout} {v : State}

theorem joint_ratio {x X H h y d D : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (hX : x ≤ X)
    (hh : 0 ≤ h) (hh' : h ≤ H) (hu : H ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ D - X) (hD : y * D < 1) :
    (1 - y * D) * (1 - y * (x * (1 - h))) ≤ (1 - y * (x + d)) * (1 - y * (X * (1 - H))) := by
  have hm : x * (1 - h) ≤ D := by
    linarith only [hd,hd',hX,mul_nonneg hx hh]
  have hp := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hm hy).trans hD.le)
  have ha : X + d ≤ D := by linarith only [hd']
  have hb := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ((add_le_add hX le_rfl).trans ha)
    hy).trans hD.le)
  have hf := mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left ha hy) 1) hp
  have hg := mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hh' 1) (hx.trans hX)) hy) 1) hb
  have hk := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hX))
    (add_nonneg hh (mul_nonneg (mul_nonneg hy hd) (sub_nonneg.mpr (hh'.trans hu))))
  linarith only [hf,hg,hk]

theorem gap_pos {y z : ℝ} (hp : 0 < y) (hi : y < t.i) (hz : z ≤ t.I) :
    0 < 1 - y * z := by
  have hh : y * t.I < 1 := by
    rw [Layout.I,mul_one_div]
    exact (div_lt_one (one_pos.trans t.wi)).mpr hi
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hz hp.le).trans_lt hh)

theorem dI (t : Layout) : t.D < t.I := t.DV.trans (t.VT.trans t.TI)

theorem gap_h (t : Layout) : 1 / t.h < t.I :=
  one_div_lt_one_div_of_lt (one_pos.trans t.wi) (t.ix.trans t.xh)

theorem gap_le {x y h d : ℕ} (hy : 0 < val y) (hi : val y < t.i)
    (hx : val x ≤ t.X) (hh : val h ≤ t.H) (hd : val d ≤ t.D - t.X)
    (he : 0 < val (compD y (mulU x (scale - h)))) :
    (1 - val y * t.D) / (1 - val y * (1 / t.h)) ≤
      val (compU y (x + d)) / val (compD y (mulU x (scale - h))) := by
  have hp := gap_pos hy hi (dI t).le
  have hm := gap_pos hy hi (gap_h t).le
  have hs : val x * (1 - val h) ≤ t.I :=
    (mul_le_of_le_one_right (nn x) (sub_le_self _ (nn _))).trans (hx.trans t.XI.le)
  have hf := prod_upper (le_refl (val x)) (diff_upper unit.ge (le_refl (val h)))
    (sub_pos.mpr (hh.trans_lt (H1 t))).le
  have hr := mul_nonneg (nn x) (sub_pos.mpr (hh.trans_lt (H1 t))).le
  have hl := diff_lower unit.le (prod_upper (le_refl (val y)) hf hr)
    (sub_nonneg.mp (gap_pos hy hi hs).le)
  have hq := diff_upper unit.ge (prod_lower (le_refl (val y)) (sum x d).le)
  have hc := joint_ratio hy.le (nn _) hx (nn _) hh (H1 t).le (nn _) hd (sub_pos.mp hp)
  rw [H_eq] at hc
  rw [div_le_div_iff₀ hm he]
  exact (mul_le_mul_of_nonneg_left hl hp.le).trans
    (hc.trans (mul_le_mul_of_nonneg_right hq hm.le))

end SPR.N9.SingleLate
end
