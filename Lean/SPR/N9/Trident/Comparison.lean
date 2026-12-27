import SPR.N9.Trident.Constant

/-!
# The price at the first weak root
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Upper

variable {B : Data} (A : Upper B)

theorem compare (I : Interp B) :
    (A.ρ * B.r + A.ν) * (B.j * B.p) < B.γ * I.ω * I.ζ * (B.x * B.v) := by
  obtain ⟨f,i,n,hr,hb,hu,hv,hm,hp,he⟩ := A.paid
  have rc := B.ra.trans B.ac
  have ru := rc.trans B.cu
  have rv := ru.trans B.uv
  have rj := rv.trans B.vj
  have rm := rj.trans A.jm
  have rp := rm.trans B.mp
  have h₁ := sub_pos.mpr A.rb
  have h₂ := sub_pos.mpr rm
  have h₃ := sub_pos.mpr rp
  have hx : (B.d - B.r) * B.j ≤ (B.m - B.r) * B.x := by
    linarith only [mul_lt_mul_of_pos_right B.dx B.pj,mul_lt_mul_of_pos_right A.jm B.xpos,
      mul_lt_mul_of_pos_left B.xj B.rpos]
  have hi : (i - B.r) * B.p ≤ (B.p - B.r) * B.v := by
    linarith only [mul_lt_mul_of_pos_right hv B.ppos,
      mul_lt_mul_of_pos_left (B.vy.trans B.yp) B.rpos]
  let w := (A.b - B.r) ^ 2 * (B.m - B.r) ^ 2 * (B.p - B.r) ^ 2
  have hw : 0 < w := by unfold w; positivity
  have ha : (B.c - B.r) * (f - B.r) * ((B.d - B.r) * B.j) * (B.j - B.r) *
      ((i - B.r) * B.p) * (n - B.r) ≤ w * (B.x * B.v) := by
    have h₄ := sub_pos.mpr hr
    have h₅ := sub_pos.mpr (rv.trans B.vd)
    have h₆ := sub_pos.mpr rj
    have h₇ := sub_pos.mpr (ru.trans hu)
    have h₈ := sub_pos.mpr (rm.trans hm)
    have h₉ := B.pj
    have h₁₀ := B.ppos
    have h₁₁ := B.xpos
    have h₁₂ := B.vpos
    calc
      _ ≤ (A.b - B.r) * (A.b - B.r) * ((B.m - B.r) * B.x) * (B.m - B.r) *
          ((B.p - B.r) * B.v) * (B.p - B.r) := by
        gcongr <;> first | assumption | exact A.cb.le | exact A.jm.le
      _ = _ := by unfold w; ring
  have hw' : A.weight B.r = w := rfl
  rw [hw'] at he
  have hg := (mul_le_mul_of_nonneg_left ha (mul_pos B.gp (gp B)).le).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (amp I) B.gp)
      (mul_pos hw (mul_pos B.xpos B.vpos)))
  apply lt_of_mul_lt_mul_left _ hw.le
  unfold amount at he
  linarith only [hg,mul_le_mul_of_nonneg_right he (mul_pos B.pj B.ppos).le]
end Upper

end
end SPR.N9.Trident

