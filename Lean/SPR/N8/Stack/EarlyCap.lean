import SPR.N8.Stack.Early

/-!
# Two elementary consequences of the early secant
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

variable (hm : A.b < P.R.m)
include hm

theorem low_center : P.L.m < A.b := by
  by_contra! he
  linarith only [P.L.bound (A.bp.le.trans he),P.small hm,
    mul_pos (sub_pos.mpr A.ab) A.bp,
    mul_nonneg (sub_nonneg.mpr he) (add_pos A.bp (A.bp.trans_le he)).le]

theorem at_b : P.g A.b < A.d - A.a := by
  refine (P.upper_b hm).trans_le ?_
  exact (mul_le_of_le_one_right A.lam_pos.le
    (sub_le_self _ (div_pos P.L.pp (mul_pos A.ap A.bp)).le)).trans
      (A.small_lam.trans (sub_lt_sub_right A.ud A.a)).le

theorem bias : 2 * A.c - A.d < P.L.m ∧ P.L.val A.c < (A.d - A.c) ^ 2 := by
  have hab := A.ca.trans A.ab
  have h₁ := sub_pos.mpr A.ca
  have h₂ := sub_pos.mpr A.bd
  have h₃ := sub_pos.mpr hab
  have h₄ := sub_pos.mpr A.ab
  rcases le_total 0 P.L.m with hs|hs
  · have hr := (P.L.lower hs A.a).trans_lt (P.short hm hs)
    have ht : A.a-P.L.m < A.d-A.b := by nlinarith only [h₂,hr]
    refine ⟨by linarith only [ht,h₁,h₃],?_⟩
    have he := P.L.delta A.c A.a
    linarith only [P.short hm hs,he,
      mul_pos h₁ (sub_pos.mpr (P.low_center hm)), mul_pos h₂ h₃,
      mul_pos h₄ h₄,mul_pos h₁ h₁]
  · have hb := A.bp
    have hx := P.at_b hm
    rw [g,div_lt_iff₀ hb,Pair.val,quad] at hx
    have he : A.b-2*P.L.m < A.d-A.a := by
      apply lt_of_mul_lt_mul_right _ hb.le
      linarith only [hx,P.L.pp]
    have ht : A.c < A.d-A.c := by linarith only [he,hs,h₁,h₃]
    refine ⟨by linarith only [he,h₁,h₃,hs],?_⟩
    have hu := mul_lt_mul_of_pos_left hx (A.rp.trans A.rc)
    rw [Pair.val,quad]
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [hu,mul_pos h₃ (sub_pos.mpr (P.small hm)),
      mul_pos hb (mul_pos (sub_pos.mpr ht) (sub_pos.mpr (A.ab.trans A.bd))),
      mul_pos hb (mul_pos h₁ h₂)]

theorem near : P.L.val A.d < 4 * (A.d - A.c) ^ 2 := by
  linarith only [(P.bias hm).2,P.L.delta A.c A.d,
    mul_pos (sub_pos.mpr (A.ca.trans (A.ab.trans A.bd))) (sub_pos.mpr (P.bias hm).1)]

end Slice

end
end SPR.N8.Stack
