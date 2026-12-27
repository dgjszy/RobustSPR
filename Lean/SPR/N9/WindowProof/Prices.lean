import SPR.N9.WindowProof.RootGain

/-!
# Two independent lower prices for B

For the second price the intercept must be nonnegative. Clipping
the joint low input to the lower estimate for L - R ensures this.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}

theorem bill_eq (v : Data9) :
    v.F * v.μ / (1 + v.y / (1 - v.R * v.x)) = v.B := by
  have hp := v.Lp
  have ht := sub_pos.mpr (v.Ru.trans v.oneL)
  have hr := sub_pos.mpr (v.Ru.trans v.hl)
  have hy : 1 - v.R * v.x = (v.L - v.R) / v.L := by
    rw [LowWindow.Chart.x,mul_one_div,one_sub_div hp.ne']
  have hh : 1 + v.y / (1 - v.R * v.x) = (v.h - v.R) / (v.L - v.R) := by
    rw [hy,LowWindow.Chart.y,div_div_div_cancel_right₀ hp.ne',LowWindow.Chart.H]
    field_simp
    ring
  rw [hh,LowWindow.Chart.B]
  field_simp

theorem bill_le (f : Ready c v) {F m : ℕ} (hf : val F ≤ v.F) (hm : val m ≤ v.μ) :
    val (bill c F m) ≤ v.B := by
  dsimp only [bill]
  split
  · exact zero.le.trans v.Bp.le
  rename_i ha
  have hp : 0 < val (scale - mulU c.R c.X) :=
    positive.mpr (Nat.pos_of_ne_zero (by simpa using ha))
  have hr := sub_pos.mpr v.Rx
  have he := ratio_upper f.Y (diff_lower unit.le (prod_upper f.R f.X v.xp.le)
    v.Rx.le) hp
  exact (ratio_lower (prod_lower hf hm) (addU unit.ge he)
    (add_pos one_pos (div_pos v.yp hr))).trans_eq (bill_eq v)

theorem price_product {j d a F H L : ℝ} (hj : 0 ≤ j) (hl : j ≤ L)
    (hd : d ≤ j) (hf : 0 ≤ a) (ha : a ≤ F) (hh : 0 ≤ H) (he : H + d ≤ F) :
    a * j * (L + H) ≤ F * L * (j + (a - d)) := by
  have hp : j * H ≤ L * (F - d) :=
    mul_le_mul hl (by linarith only [he]) hh (hj.trans hl)
  linarith only [mul_le_mul_of_nonneg_left hp hf,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (hj.trans hl)) (sub_nonneg.mpr hd)]

theorem second_le (f : Ready c v) {F m A : ℕ} (hf : val F ≤ v.F)
    (hm : val m ≤ v.μ) (he : v.H + val A ≤ v.F) :
    val (secondBill c F m A) ≤ v.B := by
  have hj : val c.J ≤ v.L - v.R := diff_lower f.l f.R (v.Ru.trans v.oneL).le
  have hd : val (lo A c.J) ≤ val c.J := (small _ _).le.trans (min_le_right _ _)
  have ha : val (lo A c.J) ≤ val A := (small _ _).le.trans (min_le_left _ _)
  have ht := price_product (nn _) hj hd (nn _) hf v.Hp.le
    ((add_le_add le_rfl ha).trans he)
  apply down v.Bp.le
  refine (prod_lower (prod_lower (le_refl (val F)) hm) (le_refl (val c.J))).trans ?_
  rw [sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (diff_upper (le_refl (val F)) (le_refl (val (lo A c.J)))))
    v.Bp.le)
  have hr := sub_pos.mpr (v.Ru.trans v.hl)
  rw [LowWindow.Chart.B,div_mul_eq_mul_div,le_div_iff₀ hr]
  rw [LowWindow.Chart.H] at ht
  linarith only [mul_le_mul_of_nonneg_left ht v.μp.le]

theorem clamp {a : ℕ} (ha : val a ≤ v.B) : val (lo scale a) ≤ v.m := by
  rw [small,unit]
  exact min_le_min le_rfl ha

theorem lowA_le (f : Ready c v) (h : Laws v) (w : Valid s v)
    {m : ℕ} (hm : val m ≤ v.μ) : val (lowA c s m) ≤ v.a := by
  have he := prod_lower (clamp (bill_le f w.F hm))
    (prod_lower (f.r.le.trans v.Rc.le) f.r.le)
  have hr : v.m * (v.c * v.R) / v.s ≤ v.r := by
    rw [div_le_iff₀ v.sp,← mul_assoc]
    exact h.early.first.le
  have hn := addL w.sm ((ratio_lower he w.sMax v.sp).trans hr)
  apply lower_hi w.a
  apply clip v.ap.le
  rw [LowWindow.Chart.a,add_comm v.r]
  exact sub_le_sub hn w.c

end SPR.N9.WindowProof
end
