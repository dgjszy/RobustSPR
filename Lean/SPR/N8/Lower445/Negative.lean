import SPR.N8.Lower445.Origin

/-!
# Signs of the quartic at both first-band endpoints and at the third contact
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


namespace Reading

variable {B : Reading} {c : ℝ} (H : Origin B c)

theorem upper_neg (B : Reading) {v : ℝ} (h₁ : B.P.ρ < v) (h₂ : v ≤ B.P.w) :
    B.F v < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (sub_pos.mpr h₁) (sub_neg.mpr (h₂.trans_lt B.P.wf)))
      (sub_pos.mpr (h₂.trans_lt B.P.wg))) (sub_pos.mpr (h₂.trans_lt B.P.wδ))

theorem upper_pos (B : Reading) : 0 < B.F B.P.a :=
  mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr B.P.ar)
    (sub_neg.mpr (B.P.aw.trans B.P.wf))) (sub_pos.mpr (B.P.aw.trans B.P.wg)))
    (sub_pos.mpr (B.P.aw.trans B.P.wδ))

include H

theorem double {v : ℝ} (h₁ : B.P.ρ < v) (h₂ : v ≤ B.P.w) :
    2 * B.P.low B.P.r < B.P.low v := by
  have he := B.data.monoE B.P.rp (B.P.ra.trans (B.P.ar.trans h₁)).le
  rw [H.gap v] at he
  linarith only [H.atWeak, he, B.upper_neg h₁ h₂]

theorem single : 1 * B.P.low B.P.a < B.P.low B.P.w := by
  have he := B.data.monoE B.P.ap B.P.aw.le
  rw [H.gap B.P.a, H.gap B.P.w] at he
  linarith only [he, B.upper_pos, B.upper_neg B.P.rwρ le_rfl]

end Reading

end
end SPR.N8.Lower445
