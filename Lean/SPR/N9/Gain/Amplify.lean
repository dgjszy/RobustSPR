import SPR.N9.Gain.Partners

/-!
# The sharp lower gain, without a divided difference or a lost leading term
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain

noncomputable section

variable (L : Layout 5)


theorem starting :
    L.intercept * (L.a*L.b*L.x*L.y)^2 =
      L.A * L.r * L.α * L.s * L.β * (L.h*L.l) * L.γ * L.ζ := by
  have h := L.lower_eval 0
  rw [R,Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,zero_mul,zero_mul,add_zero,
    L.valid.edge_eval,L.valid.weak_eval] at h
  change (L.D.P false).coeff 4 * ((0-L.r)*(0-L.s)*(0-L.h)*(0-L.l)) *
    (L.F.coeff 4*((0-L.α)*(0-L.β)*(0-L.γ)*(0-L.ζ))) = _ at h
  unfold A F
  unfold F at h
  linarith only [h]

theorem zero_cost : L.A * L.r < L.intercept * L.a := by
  have ha : 0 < L.a := L.low.pos
  have hb : 0 < L.b := L.high.pos
  have hx : 0 < L.x := L.late.pos
  have hy : 0 < L.y := L.last.pos
  have hA := L.A_pos
  have hr := L.rp
  have h₁ := L.aα
  have h₂ := L.bv.trans L.vs
  have h₃ := L.bu.trans (L.ui.trans L.iβ)
  have h₄ := L.zero_product
  have h₅ := L.xγ
  have h₆ := L.yζ
  have hz := hy.trans h₆
  have hg := hx.trans h₅
  have ht := ha.trans h₁
  have hs := hb.trans h₂
  have hk := hb.trans h₃
  have hh := (mul_pos hx hy).trans h₄
  apply (mul_lt_mul_iff_left₀ (show 0 < L.a * L.b^2 * L.x^2 * L.y^2 by positivity)).mp
  calc
    _ = L.A*L.r*L.a*L.b*L.b*(L.x*L.y)*L.x*L.y := by ring
    _ < L.A*L.r*L.α*L.s*L.β*(L.h*L.l)*L.γ*L.ζ := by gcongr
    _ = _ := by rw [← L.starting]; ring

theorem amplitude :
    L.line L.c < L.A * ((L.c - L.r) / (L.c - L.a)) := by
  rw [line,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr L.ac)]
  have h₁ : L.c-L.a < L.delta := by
    linarith only [L.delta_normal,L.bu,L.cd]
  have h₂ : L.intercept + L.lower*(L.c-L.a) < L.A := by
    rw [intercept]
    linarith only [mul_lt_mul_of_pos_left h₁ L.lower_pos]
  linarith only [L.zero_cost,mul_lt_mul_of_pos_left h₂ L.cp]

theorem price_gain : L.pay L.c < L.cost L.c := by
  have h := L.amplitude.trans (mul_lt_mul_of_pos_left L.ratio_c L.A_pos)
  apply (mul_lt_mul_iff_left₀ (L.line_pos L.cp)).mp
  rw [L.c_read,mul_comm (L.pay L.c)]
  exact mul_lt_mul_of_pos_right h L.pay_c

/-- The gain is homogeneous in the squared frequency variable. -/
theorem gain :
    ((L.x - L.c) + Real.sqrt ((L.x - L.c) * (L.x - L.d))) ^ 2 <
      L.cost L.c * (L.x - L.c) :=
  L.Ygain.trans (mul_lt_mul_of_pos_right L.price_gain (sub_pos.mpr L.cx₅))

theorem explicit_cost :
    L.cost L.c = (L.c-L.a)*(L.c-L.b)^2*(L.x-L.c) /
      ((L.c-L.α)*(L.u-L.c)*(L.v-L.c)) := by
  have h₁ := sub_pos.mpr L.cu
  have h₂ := sub_pos.mpr L.cv
  have h₃ := sub_pos.mpr L.αc
  rw [cost,anchor,← neg_sub L.u L.c,← neg_sub L.v L.c,neg_mul_neg]
  field_simp

theorem explicit_d :
    L.cost L.d = (L.d-L.a)*(L.d-L.b)^2*(L.x-L.d) /
      ((L.d-L.α)*(L.d-L.u)*(L.d-L.v)) := by
  have h₁ := sub_pos.mpr L.ud
  have h₂ := sub_pos.mpr L.vd
  have h₃ := sub_pos.mpr L.αd
  rw [cost,anchor]
  field_simp


end
end SPR.N9.Crown.Layout


