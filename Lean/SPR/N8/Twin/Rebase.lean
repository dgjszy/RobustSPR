import SPR.N8.Central.Actual
import SPR.N8.Central.Descent

/-!
# Normalizing the second quartic at the first even root

The shorter gap established by the first three pairs allows the base
of the rising comparison to move from zero to r.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Central Chord Middle

variable (A : Central.Data)

def readingAt (t : ℝ) := J A.p₄ t/(t-A.r)

theorem rebase (hh : A.u - A.b < A.a - A.r) :
    Chord.dist A.a A.b A.r * Chord.dist A.a A.b A.u < A.b / A.a := by
  have h₁ := sub_pos.mpr A.ra
  have h₂ := sub_pos.mpr (A.ra.trans A.ab)
  have h₃ := sub_pos.mpr A.bu
  have h₄ := sub_pos.mpr (A.ab.trans A.bu)
  have h₅ := A.ap
  have hp : A.r*(A.u-A.b) < A.b*(A.a-A.r) :=
    mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (A.ra.trans A.ab) hh.le h₃ A.bp.le
  rw [Chord.dist,Chord.dist,abs_sub_comm A.b A.u,abs_sub_comm A.a A.u,
    abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,abs_of_pos h₄]
  field_simp
  linarith only [mul_pos (sub_pos.mpr A.ab) (sub_pos.mpr hp)]

theorem rise_at (hh : A.u - A.b < A.a - A.r) : readingAt A A.a < readingAt A A.b := by
  let f := Chord.dist A.a A.b
  have h₁ := (dist_small A.ab A.bu).1
  have h₂ := (dist_small A.ab (A.bu.trans A.uv)).1
  have h₃ := right A.ab (A.bu.trans A.uv) (A.vx.trans (A.xy.trans A.yN)).le
  have h₄ := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (rebase A hh) h₃ h₂ (div_pos A.bp A.ap).le
  have h₅ := mul_lt_mul_of_pos_right h₄ (mul_pos h₁ h₂)
  have h := A.early
  unfold EarlyBound at h
  dsimp only at h
  rw [A.fact.ratio_eq] at h
  have ht : f A.r < ratio A.a A.b A.p₄ := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (sq_pos_of_pos h₂) (sq_pos_of_pos h₁)).le
    dsimp only [f]
    linarith only [h,h₅]
  have ha := A.res_pos A.sa
  have hb := A.res_pos A.sb
  have hr := sub_pos.mpr A.ra
  have hs := sub_pos.mpr (A.ra.trans A.ab)
  have hc := A.pos
  dsimp only [f] at ht
  rw [Chord.dist,ratio,abs_of_pos ha,abs_of_pos hb,abs_of_pos hr,abs_of_pos hs,
    div_lt_div_iff₀ hr ha] at ht
  unfold readingAt J
  field_simp
  linarith only [ht]

theorem fall_at : readingAt A A.y < readingAt A A.x := by
  have h₁ := sub_pos.mpr A.yn
  have h₂ := sub_pos.mpr (A.xy.trans A.yn)
  have h₃ := Z_pos A.pos A.xr (A.xy.trans A.yn) (A.res_pos A.px)
  have h := mul_lt_mul_of_pos_right A.z_fall h₁
  have ht := h.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left A.xy _) h₃)
  simpa only [Z,div_mul_eq_div_div,div_mul_cancel₀ _ h₁.ne',div_mul_cancel₀ _ h₂.ne',
    readingAt] using ht

end
end SPR.N8.Twin
