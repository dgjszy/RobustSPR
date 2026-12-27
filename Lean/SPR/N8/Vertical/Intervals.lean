import SPR.N8.Vertical.Form

/-!
# The inverse map takes the two endpoints to the actual weak roots
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Twin
open Horizontal (node node_id Frame)

namespace Projection

variable {A : Layout} {F : Frame} (p : Projection A F)


def den (F : Frame) (z : ℝ) := 1+F.s*z
def arg (A : Layout) (F : Frame) (z : ℝ) := node A.c A.d F.s 1 z

theorem row {z : ℝ} (hz : -1 ≤ z) : 0 < den F z := by
  unfold den
  linarith only [F.st,mul_le_mul_of_nonneg_left hz F.sp.le]

include p

theorem near_eval {z : ℝ} (hz : -1 ≤ z) :
    (A.s - arg A F z) * den F z = (A.s - A.d) * (1 - F.k * z) := by
  have he := node_id (c := A.c) A.sd.ne (show 1+F.s*z ≠ 0 from (row hz).ne')
  rw [p.s,neg_mul,← sub_eq_add_neg] at he
  exact he

theorem far_eval {z : ℝ} (hz : -1 ≤ z) :
    (A.h - arg A F z) * den F z = (A.h - A.d) * (1 + z) := by
  have he := node_id (c := A.c) A.dh.ne' (show 1+F.s*z ≠ 0 from (row hz).ne')
  rw [p.h,one_mul] at he
  exact he

theorem near_root : arg A F (1 / F.k) = A.s := by
  have hv := (neg_one_lt_zero.trans (one_div_pos.mpr F.kp)).le
  have ht := p.near_eval hv
  rw [mul_one_div,div_self F.kp.ne',sub_self,mul_zero] at ht
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (row hv).ne')).symm

theorem far_root : arg A F (-1) = A.h := by
  have ht := p.far_eval (z := -1) le_rfl
  rw [add_neg_cancel,mul_zero] at ht
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (row le_rfl).ne')).symm

theorem window {z : ℝ} (hz : -1 < z) (ht : F.k * z < 1) :
    A.s < arg A F z ∧ arg A F z < A.h := by
  have he := (row (F := F) hz.le)
  have h₁ := p.near_eval hz.le
  have h₂ := p.far_eval hz.le
  exact ⟨sub_neg.mp (neg_of_mul_neg_left
    (h₁.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr A.sd) (sub_pos.mpr ht))) he.le),
    sub_pos.mp (pos_of_mul_pos_left
      (h₂.trans_gt (mul_pos (sub_pos.mpr A.dh) (by linarith only [hz]))) he.le)⟩

theorem scaled {z : ℝ} (hz : -1 ≤ z) :
    arg A F z * den F z = A.d * (1 + F.s * F.O * z) := by
  have h := row (F := F) hz
  have hd := A.cp.trans A.cd
  unfold den at h ⊢
  unfold arg node
  rw [div_mul_cancel₀ _ h.ne',← p.O]
  field_simp

end Projection

end
end SPR.N8.Vertical

