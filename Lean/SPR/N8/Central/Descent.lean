import SPR.N8.Central.Ascent

/-!
# Cancel the six distance factors on the late chord

An ordinary bound suffices at r. The comparison based at zero uses
an additional strict length inequality from the early contacts.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

theorem descent {z : ℝ} (hz : 0 ≤ z) (hzx : z < A.x)
    (h : let f := Chord.dist A.x A.y
         f A.r * f A.s * f A.ξ ≤ f z * f A.u ^ 2) :
    G A.p₄ z A.N A.n A.y < G A.p₄ z A.N A.n A.x := by
  let f := Chord.dist A.x A.y
  have h₁ := dist_pos hzx A.xy
  have h₂ := (dist_small A.xy A.yN).1
  have h₃ := (dist_small A.xy A.yn).1
  have h₄ := dist_pos (A.uv.trans A.vx) A.xy
  have h₅ := dist_pos A.vx A.xy
  have h₆ := dist_small A.xy (A.yh.trans A.hl)
  have ht := A.late
  unfold LateBound at ht
  dsimp only at ht h
  rw [A.ratio_G hz hzx A.xy A.yN] at ht
  have hg := div_pos (Z_pos A.pos hzx (A.xy.trans A.yn) (A.res_pos A.px))
    (sub_pos.mpr (A.xy.trans A.yN))
  apply (div_lt_one hg).mp
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos h₁ h₂) h₃).le
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (f A.u * f A.v))
  refine ht.trans_le ?_
  have hh := mul_le_mul_of_nonneg_right h
    (mul_pos (mul_pos (mul_pos (sq_pos_of_pos h₅) h₆.1) h₂) h₃).le
  have he := mul_le_mul_of_nonneg_left h₆.2.le
    (mul_pos (mul_pos (mul_pos (mul_pos h₁ (sq_pos_of_pos h₄)) (sq_pos_of_pos h₅)) h₂) h₃).le
  unfold f
  linarith only [hh,he]

theorem xr : A.r < A.x := A.rs.trans A.sx

theorem regular : G A.p₄ A.r A.N A.n A.y < G A.p₄ A.r A.N A.n A.x := by
  apply A.descent A.rp.le A.xr
  dsimp only
  rw [mul_assoc, pow_two]
  have hx := A.uv.trans A.vx
  have h₁ := left A.xy A.su.le hx
  have h₂ := left A.xy (A.ξb.trans A.bu).le hx
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (dist_nonneg _ _ _) (dist_nonneg _ _ _)) (dist_nonneg _ _ _)

theorem z_fall : Z A.p₄ A.r A.n A.y < Z A.p₄ A.r A.n A.x := by
  have h₁ := sub_pos.mpr A.yN
  have h₂ := sub_pos.mpr (A.xy.trans A.yN)
  have h₃ := Z_pos A.pos A.xr (A.xy.trans A.yn) (A.res_pos A.px)
  have h := (div_lt_div_iff₀ h₁ h₂).mp A.regular
  exact lt_of_mul_lt_mul_right (h.trans (mul_lt_mul_of_pos_left
    (sub_lt_sub_left A.xy A.N) h₃)) h₂.le

end Data

end
end SPR.N8.Central
