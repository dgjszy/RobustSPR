import SPR.N9.Coupled.Pole

/-!
# Two equal values and a one-sided gain
-/
namespace SPR.N9.Coupled
noncomputable section

open Polynomial Bands Ratio Shift

variable {r a u v p o : ℝ}
open Real

private theorem priced {w : ℝ} (ra : r < a) (au : a < u) (uv : u < v)
    (vw : v < w) (wo : w < o)
    (h : step u v a + step u v w = step u v r + step u v o) :
    (u-r)*(o-u)/((u-a)*(w-u)) = (v-r)*(o-v)/((v-a)*(w-v)) := by
  have h₁ := sub_pos.mpr (ra.trans au)
  have h₂ := sub_pos.mpr au
  have h₃ := sub_pos.mpr (uv.trans vw)
  have h₄ := sub_pos.mpr ((uv.trans vw).trans wo)
  have h₅ := sub_pos.mpr ((ra.trans au).trans uv)
  have h₆ := sub_pos.mpr (au.trans uv)
  have h₇ := sub_pos.mpr vw
  have h₈ := sub_pos.mpr (vw.trans wo)
  apply log_injOn_pos (by rw [Set.mem_Ioi]; positivity)
    (by rw [Set.mem_Ioi]; positivity)
  simp only [step,changeLog,← neg_sub w u,← neg_sub w v,
    ← neg_sub o u,← neg_sub o v,log_neg_eq_log] at h
  repeat rw [log_div (by positivity) (by positivity)]
  repeat rw [log_mul (by positivity) (by positivity)]
  linarith only [h]

theorem choose_move (ra : r < a) (au : a < u) (uv : u < v) (vp : v < p) (po : p < o)
    (h : step u v a - step u v r < step u v o - step u v p) :
    Nonempty (Move r a u v p o) := by
  obtain ⟨w,⟨pw,wo⟩,he⟩ := pole ra au uv vp po h
  have h₁ := sub_pos.mpr au
  have h₂ := sub_pos.mpr ((uv.trans vp).trans pw)
  have h₃ := sub_pos.mpr (au.trans uv)
  have h₄ := sub_pos.mpr (vp.trans pw)
  refine ⟨⟨w,(u-r)*(o-u)/((u-a)*(w-u)),pw,wo.le,?_,?_,?_⟩⟩
  · exact (one_le_div (mul_pos h₁ h₂)).mpr
      (mul_le_mul (sub_le_sub_left ra.le u) (sub_le_sub_right wo.le u) h₂.le
        (sub_pos.mpr (ra.trans au)).le)
  · rw [← neg_sub w u,← neg_sub o u,mul_neg,mul_neg,mul_neg,
      div_mul_cancel₀ _ (mul_pos h₁ h₂).ne']
  rw [priced ra au uv (vp.trans pw) wo he,← neg_sub w v,← neg_sub o v,
    mul_neg,mul_neg,mul_neg,div_mul_cancel₀ _ (mul_pos h₃ h₄).ne']

end
end SPR.N9.Coupled
