import SPR.N9.SingleRatio.Quadratic
import SPR.N9.SingleCalc.Quote

/-!
# Use the actual numerator and denominator at both dyadic endpoints

If the rounded floor is positive, both endpoints lie strictly before
the first zero of the true numerator. Thus the same quadratic is
valid on both sides.
-/

noncomputable section
namespace SPR.N9.SingleRatio
open Dyadic SingleCalc

variable {s r c e m : ℝ} {G R C E y : ℕ}

theorem before (hs : s ≤ val G) (hm : 0 < m)
    (hy : m ≤ val (residue y G R C E)) : s * val y < 1 := by
  have hh := hm.trans_le hy
  by_contra! hn
  have hh' := hn.trans (prod_upper hs (le_refl (val y)) (nn y))
  have he : compD G y = 0 := Nat.sub_eq_zero_of_le
    (Dyadic.le.mp (unit.le.trans hh'))
  simp [SingleCalc.residue,he,mulD,divD] at hh

theorem endpoint (hs : s ≤ val G) (hr : r ≤ val R) (hc : val C ≤ c)
    (he : val E ≤ e) (hr' : r ≤ s) (hc' : c ≤ s) (he' : e ≤ s)
    (hm : 0 < m) (hy : m ≤ val (residue y G R C E)) :
    0 ≤ gap s r c e m (val y) := by
  have hh := before hs hm hy
  have hp {x : ℝ} (hx : x ≤ s) : 0 < 1 - x * val y :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_right hx (nn y)).trans_lt hh)
  have hs₁ : val (compD G y) ≤ 1 - s * val y :=
    diff_lower unit.le (prod_upper hs le_rfl (nn _)) hh.le
  have hr₁ : val (compD R y) ≤ 1 - r * val y :=
    diff_lower unit.le (prod_upper hr le_rfl (nn _)) (sub_nonneg.mp (hp hr').le)
  have hc₁ : 1 - c * val y ≤ val (compU C y) := diff_upper unit.ge (prod_lower hc le_rfl)
  have he₁ : 1 - e * val y ≤ val (compU E y) := diff_upper unit.ge (prod_lower he le_rfl)
  have hh' := hy.trans (ratio_lower (prod_lower hs₁ hr₁) (prod_upper hc₁ he₁ (hp he').le)
    (mul_pos (hp hc') (hp he')))
  exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos (hp hc') (hp he'))).mp hh')

end SPR.N9.SingleRatio
end
