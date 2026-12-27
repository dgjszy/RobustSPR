import SPR.N8.Stack.Remaining
import SPR.N8.Stack.Growth
import SPR.N8.Stack.FinalRoots

/-!
# Both net tests use the same upper margin
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem d_nonneg {l : ℝ} (hl : 0 ≤ l) (ha : l ≤ B.α) : 0 ≤ B.frame.D l :=
  div_nonneg (sub_nonneg.mpr (ha.trans (B.left_over.le.trans B.ceiling)))
    (add_nonneg zero_le_one (mul_nonneg B.frame.hp.le hl))

theorem short_side {l : ℝ} (hl : 0 ≤ l) (ha : l ≤ B.α) :
    B.a - B.frame.D l ≤ B.i * (1 + B.frame.D l * B.h) := by
  have hi := add_pos one_pos (mul_pos B.ip B.tp)
  have hu : 1+B.t*B.Ξ ≤ (1+l*B.t)*(1+B.frame.D l*B.t) := by
    linarith only [mul_le_mul_of_nonneg_left (B.adjusted hl
      (ha.trans B.left_over.le)) B.tp.le]
  have he := mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_right ha B.tp.le) 1) (add_pos one_pos (mul_pos B.ap B.tp)).le
  have hv := he.trans_lt (B.even.trans_le (mul_le_mul_of_nonneg_left hu hi.le))
  have ht : B.a-B.frame.D l < B.i*(1+B.frame.D l*B.t) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hl B.tp.le)) B.tp).le
    linarith only [hv]
  exact ht.le.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left B.th.le (B.d_nonneg hl ha)) _) B.ip.le)

theorem inside {l : ℝ} (hl : 0 ≤ l) (ha : l ≤ B.α) :
    (B.frame.a - B.frame.D l) * B.frame.I ≤ B.frame.q * (1 - B.frame.a + B.frame.D l)+
      B.frame.R * (1 - B.frame.s) * B.frame.D l := by
  have hh := B.short_side hl ha
  rw [B.ie,div_mul_eq_mul_div,le_div_iff₀ (add_pos B.Xp B.ii)] at hh
  rw [B.fq,B.fr]
  change (B.a-B.frame.D l)*(B.I/B.F) ≤
    B.X/B.F*(1-B.a+B.frame.D l)+B.H/B.F*(1-B.X/B.H)*B.frame.D l
  have hi := B.Hp
  have hf := B.fp
  field_simp
  linarith only [hh,congrArg (fun x => B.frame.D l*x) B.Hx]

theorem long_side : (B.G - A.x) * (1 - B.frame.δ) ≤ B.H - B.X := by
  have hu := B.odd
  have hv := sub_pos.mpr B.xg
  have hh := sub_pos.mpr (A.xy.trans A.yh)
  rw [χ,χ,div_mul_eq_mul_div,div_lt_div_iff₀ hv hh] at hu
  have he : (B.G-A.x)*(1-(B.h-B.t)*B.Ξ) < A.h-A.x := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr A.xy).le
    have ht : (A.y-A.x)*(B.h-B.t) = B.t*(A.h-A.y) := by
      linarith only [congrArg (fun x => x*B.t) B.xh',congrArg (fun x => x*B.h) B.xt]
    linarith only [hu,congrArg (fun x => (B.G-A.x)*B.Ξ*x) ht]
  unfold H X
  linarith only [he,mul_le_mul_of_nonneg_left B.left_cut hv.le]

theorem outside :
    B.frame.G - B.frame.q ≤ B.frame.R * (1 - B.frame.s) / (1 - B.frame.δ) := by
  rw [le_div_iff₀ (sub_pos.mpr (Screen.dt (F := B.frame))),B.fr,B.fq]
  change ((B.γ-A.d)/B.F-B.X/B.F)*(1-B.frame.δ) ≤ B.H/B.F*(1-B.X/B.H)
  have hf := B.fp
  have hh := B.Hp
  have hg : B.γ-A.d-B.X ≤ B.G-A.x := by unfold X; linarith only [B.γG]
  field_simp
  linarith only [B.long_side,mul_le_mul_of_nonneg_right hg
    (sub_pos.mpr (Screen.dt (F := B.frame))).le]

end Model

end
end SPR.N8.Stack
