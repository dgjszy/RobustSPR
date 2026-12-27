import SPR.N8.Triple.Cubic
import SPR.N8.Triple.Seventh

/-!
# Reading the upper triple at the first weak even root
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five

namespace Upper

variable {B : Data} (A : Upper B)

theorem compare (I : Interp B) :
    (A.ρ * B.r + A.ν) * (B.j * B.p) < B.γ * I.ω * I.ζ * (B.x * B.v) := by
  obtain ⟨f,i,n,hr,hb,hu,hv,hm,hp,he⟩ := A.rootValue
  have rc := B.ra.trans B.ac
  have ru := rc.trans B.cu
  have rv := ru.trans B.uv
  have rj := rv.trans B.vj
  have rm := rj.trans A.jm
  have rp := rm.trans B.mp
  have h₁ := sub_pos.mpr A.rb
  have h₂ := sub_pos.mpr rm
  have h₃ := sub_pos.mpr rp
  have hx : (B.d-B.r)*B.j ≤ (B.m-B.r)*B.x := by
    linarith only [mul_lt_mul_of_pos_right B.dx B.pj,mul_lt_mul_of_pos_right A.jm B.xpos,
      mul_lt_mul_of_pos_left B.xj B.rpos]
  have hi : (i-B.r)*B.p ≤ (B.p-B.r)*B.v := by
    linarith only [mul_lt_mul_of_pos_right hv B.ppos,
      mul_lt_mul_of_pos_left (B.vy.trans B.yp) B.rpos]
  let w := (A.b-B.r)^2*(B.m-B.r)^2*(B.p-B.r)^2
  have hw : 0 < w := by unfold w; positivity
  have ha : (B.c-B.r)*(f-B.r)*((B.d-B.r)*B.j)*(B.j-B.r)*((i-B.r)*B.p)*(n-B.r) ≤
      w*(B.x*B.v) := by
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
      _ ≤ (A.b-B.r)*(A.b-B.r)*((B.m-B.r)*B.x)*(B.m-B.r)*((B.p-B.r)*B.v)*(B.p-B.r) := by
        gcongr <;> first | assumption | exact A.cb.le | exact A.jm.le
      _ = _ := by unfold w; ring
  have hh : (A.ρ*B.r+A.ν)*B.r < A.ρ*A.L.val B.r := by
    unfold ν Twin.Pair.val Twin.quad
    linarith only [mul_pos A.pos A.L.pp]
  have hg := (mul_le_mul_of_nonneg_left ha (mul_pos (mul_pos B.gp B.rpos) (gp B)).le).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (amp I) (mul_pos B.gp B.rpos))
      (mul_pos hw (mul_pos B.xpos B.vpos)))
  rw [A.factor,Layout.T] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos B.rpos hw).le
  have hl := mul_lt_mul_of_pos_right hh (mul_pos hw (mul_pos B.pj B.ppos))
  rw [sub_sq_comm B.r A.b,sub_sq_comm B.r B.m,sub_sq_comm B.r B.p] at he
  change A.ρ*(w*A.L.val B.r) = _ at he
  linarith only [hl,hg,congrArg (fun a : ℝ => a*(B.j*B.p)) he]

end Upper

end
end SPR.N8.Triple
