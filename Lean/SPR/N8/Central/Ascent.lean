import SPR.N8.Central.Normalize

/-!
# Lower bound for the rise on the first chord

The late upper odd factor cancels exactly, leaving the two middle
factors and the strictly smaller-than-one last even multiplier.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

theorem at_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Chord.dist a b 0 = b / a := by
  simp [Chord.dist,abs_of_pos ha,abs_of_pos (ha.trans hab)]

theorem rise_ratio :
    let f := Chord.dist A.a A.b
    1 < A.g A.b / A.g A.a * (f A.u * f A.v) := by
  let f := Chord.dist A.a A.b
  have hb := A.bx.trans (A.xy.trans A.yN)
  have h₀ := dist_pos A.ap A.ab
  have h₁ := (dist_small A.ab A.bu).1
  have h₂ := (dist_small A.ab (A.bu.trans A.uv)).1
  have h₃ := (dist_small A.ab hb).1
  have h₄ := dist_small A.ab (hb.trans A.Nn)
  have h₅ := mul_pos h₁ h₂
  have h₆ := mul_pos (mul_pos h₀ h₃) h₅
  have h := A.early
  unfold EarlyBound at h
  dsimp only at h
  rw [A.ratio_G (le_refl 0) A.ap A.ab hb] at h
  rw [← at_zero A.ap A.ab] at h
  have hd : 1 ≤ A.g A.b/A.g A.a*(f A.u*f A.v)*f A.n := by
    apply le_of_mul_le_mul_right _ h₆
    unfold g
    dsimp only [f]
    linarith only [h]
  exact hd.trans_lt (mul_lt_of_lt_one_right (mul_pos (div_pos A.gb A.ga) h₅) h₄.2)

theorem rise : A.g A.a < A.g A.b := by
  have h₁ := dist_small A.ab A.bu
  have h₂ := dist_small A.ab (A.bu.trans A.uv)
  have h₃ := (mul_lt_of_lt_one_right h₁.1 h₂.2).trans h₁.2
  exact (one_lt_div A.ga).mp
    (A.rise_ratio.trans (mul_lt_of_lt_one_right (div_pos A.gb A.ga) h₃))

theorem value_rise : A.g A.a * ((A.u - A.a) * (A.d - A.a)) <
    A.g A.b * ((A.u - A.b) * (A.d - A.b)) := by
  have h₁ := sub_pos.mpr A.bu
  have h₂ := sub_pos.mpr (A.ab.trans A.bu)
  have h₃ := sub_pos.mpr (A.bu.trans A.ud)
  have h₄ := sub_pos.mpr (A.ab.trans (A.bu.trans A.ud))
  have h := right A.ab (A.bu.trans A.uv) A.vd.le
  have h₅ := mul_le_mul_of_nonneg_left h (dist_small A.ab A.bu).1.le
  have hh := A.rise_ratio.trans_le (mul_le_mul_of_nonneg_left h₅ (div_pos A.gb A.ga).le)
  rw [Chord.dist,Chord.dist,abs_sub_comm A.b A.u,abs_sub_comm A.a A.u,
    abs_sub_comm A.b A.d,abs_sub_comm A.a A.d,abs_of_pos h₁,abs_of_pos h₂,
    abs_of_pos h₃,abs_of_pos h₄] at hh
  have hp := A.ga
  field_simp at hh
  linarith only [hh]

end Data

end
end SPR.N8.Central
