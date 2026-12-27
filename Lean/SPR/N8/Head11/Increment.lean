import SPR.N8.Slope.Origin

/-!
# Residual increment and the derivative at the right endpoint
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open Five Slope Slope.Axis

variable {B : Data} (F : Axis B)

def value := 1-F.s*F.h+F.r*F.h^2

theorem readL : B.L.val B.u = B.L.val B.v * value F := by
  have h₀ := F.lp
  have h₁ := F.pos
  unfold value s r h
  field_simp
  unfold Twin.Pair.val Twin.quad
  ring

theorem changeL (he : B.L.val B.v * (B.y - B.v) < B.L.val B.u * (B.y - B.u)) :
    1 < (1 + F.x * F.h) * value F := by
  have hh : 1+F.x*F.h = (B.y-B.u)/(B.y-B.v) := by
    have hx := F.pos
    have hy := sub_pos.mpr B.vy
    unfold x h
    field_simp
    ring
  rw [hh,div_mul_eq_mul_div,one_lt_div (sub_pos.mpr B.vy)]
  apply lt_of_mul_lt_mul_left _ F.lp.le
  rw [readL F] at he
  linarith only [he]

theorem riseL (hm : B.L.m < 0) (he : 1 < (1 + F.x * F.h) * value F) :
    1 - value F ≤ F.s * F.h ∧ F.s * F.h < 2 * (F.x * F.h) := by
  have hh : F.s*F.h < 2*(1-value F) := by
    have h₀ := F.lp
    have h₁ := F.pos
    unfold value s r h
    field_simp
    linarith only [mul_pos (sub_pos.mpr B.uv) (sub_pos.mpr (hm.trans B.upos))]
  have hi : 1-value F < F.x*F.h := by
    by_contra! hn
    linarith only [he,hn,mul_nonneg (mul_pos F.xp F.hp).le
      ((mul_pos F.xp F.hp).le.trans hn),mul_pos F.xp F.hp]
  refine ⟨?_,by linarith only [hh,hi]⟩
  unfold value
  have hr : 0 < F.r := div_pos (sq_pos_of_pos F.pos) F.lp
  linarith only [mul_nonneg hr.le (sq_nonneg F.h)]

end
end SPR.N8.Head11
