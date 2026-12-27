import SPR.N8.Triple.Window

/-!
# Positivity of the slope in the amplitude parameter
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

namespace Window

variable (W : Window)

theorem spanM : W.a + 2 * (1 - W.z) < W.z * W.M :=
  W.span.trans (mul_lt_mul_of_pos_left W.om W.zp)

theorem bottom : (W.a + 2 * (1 - W.z)) / W.z ≤ W.M :=
  (div_le_iff₀ W.zp).mpr (by linarith only [W.spanM])

theorem bottom_pos : 0 < (W.a + 2 * (1 - W.z)) / W.z :=
  div_pos (add_pos_of_pos_of_nonneg W.ap (mul_nonneg (by norm_num)
    (sub_nonneg.mpr W.z1))) W.zp

theorem slope : 0 < W.s := by
  have hv (hf : 7/5 ≤ W.f) (hm : 3/4 ≤ W.M) : 1 < W.z*(W.f*(1+W.M)-1) := by
    have hp := mul_le_mul_of_nonneg_left hf (mul_pos W.zp (add_pos zero_lt_one W.pm)).le
    rcases le_total (3/4) W.z with h|h
    · linarith only [hp,h,mul_le_mul_of_nonneg_left hm W.zp.le]
    · linarith only [hp,h,W.spanM,W.ap]
  have hh : 1 < W.z*(W.f*(1+W.M)-1) := by
    rcases W.branches with ⟨hf,_,hm,_⟩|⟨hf,_,hm,_⟩|⟨hf,_,hz,_⟩
    · exact hv hf.ge (by linarith only [hm,W.ap])
    · exact hv (by linarith only [hf]) (by linarith only [hm,W.ap])
    · rw [hf]
      linarith only [W.spanM,hz,W.ap]
  have h₁ := zero_lt_one.trans_le W.pf
  have h₂ := W.pm
  unfold s R
  field_simp
  linarith only [hh]

theorem tiny (ha : W.a < 1 / 16) (hm : 3 / 4 ≤ W.M) : 1 / 2 ≤ W.M - W.O := by
  have hq : W.a^2 < (1/16)^2 := pow_lt_pow_left₀ ha W.ap.le (by decide)
  have hz : 3/4 < W.z := by linarith only [W.width,hq]
  linarith only [hm,ha,hq,W.upper,mul_lt_mul_of_pos_right hz W.po]

end Window

end
end SPR.N8.Triple
