import SPR.N9.Quartet.Close

/-!
# The quotient on the whole interval before the lower odd root
-/
namespace SPR.N9.Quartet
noncomputable section

open Polynomial Bands Ratio Normal Filter Topology Set

/-- All seven rows refer to one set of unscaled data. -/
structure Strip (D : Data) where
  ok : D.Valid
  first : Pin D 0 true
  a₁ : Pin D 3 false
  a₂ : Pin D 3 true
  b₁ : Pin D 4 false
  b₂ : Pin D 4 true
  right : Pin D 6 true
  last : Pin D 8 false

/-- The part removed from the lowest sheet by crossing the even width. -/
def portion (D : Data) (t : ℝ) :=
  (-(D.P false).eval t * (D.W false).eval t) / (D.Q false false).eval t

namespace Strip

variable {D : Data} (R : Strip D)

include R

theorem hN : D.w 5 < D.z true false 2 :=
  R.ok.before true false 2 5 (by decide) (by decide) (by decide) (by decide)

theorem Nl : D.z true false 2 < D.w 7 :=
  R.ok.after true false 2 7 (by decide) (by decide) (by decide) (by decide)

theorem hp : 0 < D.w 5 := R.ok.wpos 5 (by decide) (by decide)

theorem left_positive : 0 < (D.Q false false).eval (D.w 5) := by
  have h₂ : D.w 2 < D.w 5 := R.ok.mono 2 5 (by decide) (by decide) (by decide)
  have h₄ : D.w 4 < D.w 5 := R.ok.mono 4 5 (by decide) (by decide) (by decide)
  have h₆ : D.w 5 < D.w 6 := R.ok.mono 5 6 (by decide) (by decide) (by decide)
  have h₈ : D.w 5 < D.w 8 := R.ok.mono 5 8 (by decide) (by decide) (by decide)
  have hb : D.z true false 1 < D.w 5 :=
    R.ok.after true false 1 5 (by decide) (by decide) (by decide) (by decide)
  rw [Data.Q,eval_add,eval_mul,R.ok.weak false 5 (by decide) (by decide) (by decide),
    zero_mul,zero_add,eval_mul,eval_mul,eval_X,R.ok.weak_eval]
  exact mul_pos (mul_pos R.hp (mul_pos (R.ok.lead _)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₄)) (sub_neg.mpr h₆)) (sub_neg.mpr h₈))))
    (R.ok.third true false hb R.hN)

theorem removed {t : ℝ} (ht : D.w 5 < t) (hb : t ≤ D.z true false 2) :
    0 < -(D.P false).eval t * (D.W false).eval t := by
  have h₁ := (R.ok.mono 1 5 (by decide) (by decide) (by decide)).trans ht
  have h₃ := (R.ok.mono 3 5 (by decide) (by decide) (by decide)).trans ht
  rw [R.ok.weak_eval]
  exact mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (R.ok.lead _)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₃))
      (sub_pos.mpr ht)) (sub_neg.mpr (hb.trans_lt R.Nl))))) (R.ok.pos _ _ (R.hp.trans ht))

theorem saving {t : ℝ} (ht : D.w 5 ≤ t) :
    -(D.P false).eval t * (D.W false).eval t ≤ (D.Q false false).eval t := by
  have h := (R.ok.sheet true false).nonneg t (R.hp.le.trans ht)
  simp only [Data.W,Data.Q,eval_add,eval_mul,eval_sub] at h ⊢
  linarith only [h]

theorem positive {t : ℝ} (ht : t ∈ Icc (D.w 5) (D.z true false 2)) :
    0 < (D.Q false false).eval t := by
  rcases ht.1.eq_or_lt with h|h
  · exact h ▸ R.left_positive
  exact (R.removed h ht.2).trans_le (R.saving ht.1)

end Strip

end
end SPR.N9.Quartet
