import SPR.N8.Stack.Choose

/-!
# Retaining all three late distances on one factor
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

variable (hm : A.b < P.R.m)

include hm

theorem fast : P.L.val A.a * A.b < P.L.val A.b * A.a := by
  have he := P.early_rise
  rw [quotient,quotient,sub_zero,sub_zero,div_lt_div_iff₀ A.ap A.bp] at he
  have ht : P.R.val A.b < P.R.val A.a := by
    rw [← sub_neg,P.R.delta]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr A.ab) (by linarith only [A.ab,hm])
  apply lt_of_mul_lt_mul_right _ P.pa.2.le
  linarith only [he,mul_lt_mul_of_pos_left ht (mul_pos P.pb.1 A.ap)]

theorem small : P.L.p < A.a * A.b := by
  have hs := sub_pos.mpr (P.fast hm)
  rw [P.L.chord] at hs
  exact sub_pos.mp (pos_of_mul_pos_right hs (sub_pos.mpr A.ab).le)

theorem paid :
    ∃ z : ℝ, z < A.x ∧ Base A.toLayout z ∧
      P.L.val A.x * (A.y - z) ≤ P.L.val A.y * (A.x - z) := by
  by_cases h : P.L.val A.x*(A.y-A.r) ≤ P.L.val A.y*(A.x-A.r)
  · exact ⟨_,A.xr,base A,h⟩
  have h₁ := sub_neg.mpr (lt_of_not_ge h)
  rw [change] at h₁
  have h₂ := sub_neg.mp (neg_of_mul_neg_right h₁ (sub_pos.mpr A.xy).le)
  have hb := A.ra.trans A.ab
  have hl := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (sub_lt_sub_right A.bx A.r)
    (sub_le_sub_right (A.bx.trans A.xy).le A.r) (sub_pos.mpr hb) (sub_pos.mpr A.xr).le
  rw [← sq] at hl
  obtain ⟨ha,hb',hc⟩ := one A.ra A.ab P.pa.1 P.pb.1 P.pa.2 P.pb.2 (hl.trans h₂) hm
  refine ⟨0,A.xp,origin (P.length ha hb' hc),?_⟩
  rw [sub_zero,sub_zero,← sub_nonneg,P.L.chord]
  exact mul_nonneg (sub_pos.mpr A.xy).le (sub_nonneg.mpr
    ((P.small hm).le.trans (mul_le_mul (A.ab.trans A.bx).le
      (A.bx.trans A.xy).le A.bp.le A.xp.le)))

theorem fall :
    let f := Chord.dist A.x A.y
    P.R.val A.y < P.R.val A.x * (f A.N * f A.l * f A.n) := by
  obtain ⟨z,hz,hc,h⟩ := P.paid hm
  have he := P.late hc
  dsimp only at he ⊢
  have hx := sub_pos.mpr hz
  have hy := sub_pos.mpr (hz.trans A.xy)
  rw [ratioPair,Chord.dist,abs_of_pos hy,abs_of_pos hx,div_mul_eq_mul_div,
    div_lt_div_iff₀ (mul_pos P.px.1 P.px.2) hx] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos P.px.1 hy).le
  linarith only [he,mul_le_mul_of_nonneg_right h (P.R.nn (A.xp.trans A.xy).le)]

end Slice

end
end SPR.N8.Stack
