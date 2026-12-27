import SPR.N8.Estimate12.Order

/-!
# Gain and displacement bounds for the price comparison
-/

namespace SPR.N8.Estimate12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem first : 1 + R.base.e < R.τ := by
  have ht := H.θp
  have hn := H.Np
  have hi := H.ip
  change 1 + R.ξ / R.i < R.n / (R.θ * R.N * R.i)
  field_simp
  linarith only [H.odd₁]

theorem second : R.base.cost < R.τ := by
  change R.n / ((1 - R.ξ) * (R.n - R.ξ)) < R.n / (R.θ * R.N * R.i)
  exact div_lt_div_of_pos_left H.np (mul_pos (mul_pos H.θp H.Np) H.ip) H.odd₂

theorem sum_lt : 0 < 1 - R.ξ - R.i :=
  pos_of_mul_pos_left ((mul_pos H.ξp H.ξ1').trans H.shift)
    (sub_pos.mpr (H.iv.trans H.vn)).le

theorem broad : 1 + R.base.e / (1 + R.base.Z) ≤ R.base.b := by
  have ht := H.ξ1'
  have hi := H.ip
  have hn := sub_pos.mpr H.ξn
  change 1 + R.ξ / R.i / (1 + (R.n - 1) / (1 - R.ξ)) ≤ (1 - R.ξ) / R.i
  rw [show 1 + (R.n - 1) / (1 - R.ξ)=(R.n - R.ξ) / (1 - R.ξ) by field_simp;ring]
  field_simp
  linarith only [H.shift, mul_pos H.sum_lt (sub_pos.mpr H.ξi)]

theorem position : R.base.K * (R.n - R.h) < R.h - R.v := by
  have hq := sub_pos.mpr H.nq
  have hv := sub_pos.mpr H.vq
  have hd := H.δp
  have hn := H.n1'
  change (1 - R.v * (1 / R.δ)) * (R.n - R.ξ) / ((R.n - 1) * ((R.q - R.n) / (R.q - R.v)))*
    (R.n - R.h) < R.h - R.v
  field_simp
  linarith only [H.location]

theorem W₀ : 0 < R.W 0 := by
  simp only [Frame.W, sub_zero]
  exact div_pos (mul_pos (mul_pos (mul_pos H.hp H.Yp) H.lp) H.Op)
    (mul_pos (mul_pos H.dp H.jpos) H.Np)

omit H in
theorem W_part (t : ℝ) : R.W t = (R.h - t) * ((R.Y - t) / (R.d - t))*
    ((R.l - t) / (R.j - t)) * ((R.O - t) / (R.N - t)) := by
  simp only [Frame.W, div_eq_mul_inv, mul_inv_rev]
  ring

theorem W_bound : (1 - R.ξ / R.h) * R.W 0 < R.W R.ξ := by
  rw [W_part, W_part]
  simp only [sub_zero]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, show (1 - R.ξ / R.h) * R.h=R.h - R.ξ by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ H.hp.ne']]
  have step {u v : ℝ} (hp : 0 < u) (hu : R.ξ < u) (hv : u < v) :
      v / u < (v - R.ξ) / (u - R.ξ) := by
    rw [div_lt_div_iff₀ hp (sub_pos.mpr hu)]
    linarith only [mul_pos (sub_pos.mpr hv) H.ξp]
  have he := mul_lt_mul_of_pos_left (step H.dp H.ξd (H.dx.trans H.xY)) (sub_pos.mpr H.ξh)
  have hk := mul_lt_mul_of_pos he (step H.jpos H.ξj H.jl)
    (mul_pos (sub_pos.mpr H.ξh) (div_pos H.Yp H.dp))
    (div_pos (sub_pos.mpr H.ξl) (sub_pos.mpr H.ξj))
  exact mul_lt_mul_of_pos hk (step H.Np H.ξN H.NO)
    (mul_pos (mul_pos (sub_pos.mpr H.ξh) (div_pos H.Yp H.dp)) (div_pos H.lp H.jpos))
    (div_pos (sub_pos.mpr H.ξO) (sub_pos.mpr H.ξN))

theorem basic : R.τ * (1 - R.ξ / R.h) < R.price :=
  mul_lt_mul_of_pos_left ((lt_div_iff₀ H.W₀).mpr (H.W_bound.trans H.gain)) H.τp

end Valid

end
end SPR.N8.Estimate12
