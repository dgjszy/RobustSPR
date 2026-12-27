import SPR.N8.Twin.Fields

/-!
# The product identity at the first odd root

Keep the full value of the second quadratic. Replacing it too early by
the two anchor distances would lose information for the fourth pair.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

theorem αc : P.α < P.c := P.αb.trans P.bc
theorem cβ : P.c < P.β := P.cu.trans (P.ui.trans P.iβ)
theorem ch : P.c < P.h := P.cd.trans P.dh
theorem cv : P.c < P.v := P.cu.trans P.uv
theorem cs : P.c < P.s := P.cv.trans P.vs
theorem cl : P.c < P.l := P.ch.trans P.hl
theorem cδ : P.c < P.δ := P.cn.trans P.nδ

theorem at_c :
    ((P.A.val P.c * P.B.val P.c) * ((P.u - P.c) * (P.v - P.c)) ^ 2) =
    (P.c - P.r) * ((P.β - P.c) * (P.s - P.c))*
      ((P.c - P.α) * (P.h - P.c) * (P.g - P.c) * (P.l - P.c) * (P.δ - P.c)) := by
  have he := P.value_c
  rw [P.fact,even,upper,← neg_sub P.c P.r,← neg_sub P.c P.α] at he
  simp only [neg_mul,mul_neg,neg_neg] at he
  apply mul_left_cancel₀ P.top.ne'
  generalize P.β-P.c = t, P.s-P.c = s, P.l-P.c = l, P.c-P.α = a, P.c-P.r = r,
    P.h-P.c = h, P.g-P.c = g, P.δ-P.c = d at he ⊢
  linarith only [he]

theorem mass :
    (P.c - P.α) * (P.h - P.c) * (P.g - P.c) * (P.l - P.c) * (P.δ - P.c) <
      ((P.c - P.a) + (P.c - P.b)) * ((P.u - P.c) * (P.v - P.c)) * P.B.val P.c := by
  have h₁ := sub_pos.mpr P.cu
  have h₂ := sub_pos.mpr P.cv
  have h₃ := sub_pos.mpr P.rc
  have h₄ := sub_pos.mpr P.αc
  have h₅ := sub_pos.mpr P.ch
  have h₆ := sub_pos.mpr P.cg
  have h₇ := sub_pos.mpr P.cl
  have h₈ := sub_pos.mpr P.cδ
  have h₉ := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (sub_lt_sub_right (P.ui.trans P.iβ) P.c) (sub_le_sub_right P.vs.le P.c)
    h₂ (sub_pos.mpr P.cβ).le
  have hh := mul_nonneg (sub_nonneg.mpr P.ac.le) (sub_nonneg.mpr P.bc.le)
  let L := (P.c-P.α)*(P.h-P.c)*(P.g-P.c)*(P.l-P.c)*(P.δ-P.c)
  have hp : 0 < L := by unfold L; positivity
  have ht : (P.c-P.r)*((P.u-P.c)*(P.v-P.c))*L <
      (P.A.val P.c*P.B.val P.c)*((P.u-P.c)*(P.v-P.c))^2 := by
    rw [P.at_c]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₉ h₃) hp
  have hq := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right P.cap.le (P.B.nn P.cp.le))
    (sq_nonneg ((P.u-P.c)*(P.v-P.c)))
  apply lt_of_mul_lt_mul_left _ (mul_pos h₃ (mul_pos h₁ h₂)).le
  have hk := ht.trans_le hq
  unfold L at hk
  generalize P.c-P.r = r, P.u-P.c = u, P.v-P.c = v, P.g-P.c = g, P.l-P.c = l,
    P.h-P.c = h, P.c-P.α = a, P.δ-P.c = d at hk ⊢
  linarith only [hk]

theorem Bc :
    P.B.val P.c < (P.g - P.c) * (P.j - P.c) :=
  P.falls.at_left P.xy P.yg P.gj P.xp P.cx.le

end Data

end
end SPR.N8.Twin
