import SPR.N9.Spur.Nodes

/-!
# Two contributions of the same constant term to the pole comparison
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Interp

variable {B : Data} (I : Interp B)

/-- The units are square distances. -/
def fee := I.ζ * I.ρ * I.Ω

theorem fee_pos : 0 < I.fee := mul_pos (mul_pos I.zp I.rp) I.po

theorem fee_value : B.D.eval 0 = I.ω * (B.u * B.v * I.fee) := by
  rw [I.gap,Layout.U,fee]
  ring

theorem atV :
    B.D.eval B.v = I.ω * (B.v * ((B.y - B.v) * (B.x - B.v) * (B.v - I.β))) := by
  rw [I.gap,Layout.V,Layout.U]
  ring

theorem charge : I.fee * B.u ≤ (B.y - B.v) * (B.x - B.v) * (B.v - I.β) := by
  have h := B.dw.mono (le_refl 0) B.vpos.le
  rw [I.fee_value,I.atV] at h
  apply le_of_mul_le_mul_left _ (mul_pos I.wp B.vpos)
  linarith only [h]

/-- The divided difference of the ordinary width after removing its constant. -/
theorem distance :
    (B.u - I.β) * ((B.y - B.v) + (B.x - B.v) + (B.v - B.u)) ≤
      (B.y - B.v) * (B.x - B.v) + I.fee := by
  have h : B.v * (B.D.eval B.u - B.D.eval 0) ≤ B.u * (B.D.eval B.v - B.D.eval 0) := by
    have e (t : ℝ) := eval_eq_sum_range' (x := t) (p := B.D)
      (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)
    rw [e,e,e]
    norm_num [Finset.sum_range_succ]
    have a (i j : ℕ) := mul_nonneg (mul_nonneg (mul_nonneg B.vpos.le B.upos.le)
      (B.dw.coeff j)) (sub_nonneg.mpr (pow_le_pow_left₀ B.upos.le B.uv.le i))
    linarith only [a 1 2,a 2 3,a 3 4]
  rw [I.fee_value,I.gap,I.atV,Layout.U,Layout.V] at h
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos I.wp B.upos) B.vpos)
    (sub_pos.mpr B.uv))
  linear_combination h

theorem second :
    I.β + B.x + B.y ≤ I.ζ * (I.Ω + B.u + B.v - I.ρ) := by
  have e (t : ℝ) := (eval_eq_sum_range' (x := t) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)).symm.trans (I.gap t)
  norm_num [Finset.sum_range_succ,Layout.U,Layout.V] at e
  apply le_of_mul_le_mul_left _ I.wp
  linarith only [e 1,e (-1),e 2,e (-2),B.dw.coeff 3]

theorem payment :
    (B.y - B.v) + (B.x - B.v) - (B.u - I.β) + (2 * B.v + B.u) * (1 - I.ζ) + I.fee / B.v ≤
      I.gain B.v * (I.Ω - B.v) := by
  have := B.vpos
  rw [Interp.gain,fee]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left I.second B.vpos.le]

theorem span : (B.y - B.v) + (B.x - B.v) - (B.u - I.β) ≤ I.Ω - B.v := by
  have h := I.second.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ I.rp.le) I.zp.le)
  linarith only [h,mul_le_of_le_one_left (add_pos (add_pos I.po B.upos) B.vpos).le I.z1]

end Interp

end
end SPR.N9.Spur

