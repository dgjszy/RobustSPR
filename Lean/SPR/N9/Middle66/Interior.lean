import SPR.N9.Middle66.Even

/-!
# Eliminate the low roots using one interior evaluation of the original sheet
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

theorem interior {x : ℝ} (hx : L.h < x) (hl : x < L.l) :
    load L*((x-L.h)*(L.l-x)) <
    (L.h-L.τ)^2*(L.V x)^2*(x+I.g)*(L.w-L.v)^2 := by
  have h₀ := available hx hl
  rw [I.real,Frame.core] at h₀
  have hv := (vh L).trans hx
  have hx₁ := pow_pos (sub_pos.mpr (L.τv.trans hv)) 2
  have h₁ := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hl)
  have h₂ := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (sub_lt_sub_left hv L.w) (sub_nonneg.mpr (hl.trans L.lw).le)
      (by decide : (2:ℕ) ≠ 0)) (mul_pos (pow_pos (L.rightV (L.yh.trans hx)) 2)
        (mul_pos hx₁ (add_pos (L.vpos.trans hv) I.gp)))
  have hh : (x-L.r)*(x-L.s)*L.E.eval L.h*((x-L.h)*(L.l-x)) <
      L.V x^2*((x-L.τ)^2*(x+I.g)*(L.w-L.v)^2) := by
    linarith only [h₀,h₂]
  have h₃ := mul_le_mul_of_nonneg_right (shift hx) (mul_pos (L.even.pos _ (hpos L)) h₁).le
  apply lt_of_mul_lt_mul_right _ hx₁.le
  unfold load
  linarith only [h₃,mul_lt_mul_of_pos_left hh (pow_pos (sub_pos.mpr (L.τv.trans (vh L))) 2)]

def turn (G : Gaps) := G.H+(G.H-G.Y)/2

theorem turn_eq (G : Gaps) : turn G = G.H*(1+G.δ/2) := by
  have hh := G.hp
  rw [turn,Gaps.δ]
  field_simp

theorem high (G : Gaps) : G.H < turn G := by
  unfold turn
  linarith only [G.yh]

theorem below {G : Gaps} (S : Late66.System G) : turn G < 1 := by
  unfold turn
  linarith only [S.height,Short66.largeY S.toSource]

end
end SPR.N9.Middle66
