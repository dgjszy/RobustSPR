import SPR.N9.SplitGain.Small

/-!
# Denominator checks and the true width bound before elimination
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


theorem va : 0 < L.v - L.a := sub_pos.mpr (L.au.trans L.uv)
theorem va_one : 1 < L.v - L.a := by linarith only [show L.u = L.a + 1 from L.stepEq,L.uv]

theorem βp : 0 < L.β := by
  have ht := mul_lt_mul L.τ1 L.x1.le L.xp one_pos.le
  have he := mul_lt_mul_of_pos_right ht L.mp
  have hu := mul_lt_mul_of_pos_right L.va_one (sub_pos.mpr L.ru)
  unfold β
  have h₀ : L.u - L.r = L.m + 1 := by rw [m]; linarith only [show L.u = L.a + 1 from L.stepEq]
  linarith only [hu,he,h₀]

theorem Υp : 0 < L.Υ := mul_pos (mul_pos L.τp (pow_pos L.mp 2)) L.xp

theorem τm (ha : L.a ≤ 2) : L.τ * L.m < 1 := by
  rw [← L.meq]
  have he := mul_le_mul_of_nonneg_right ha (mul_pos L.τp (sub_pos.mpr L.τ1)).le
  linarith only [he,sq_nonneg (2 * L.τ - 1)]

theorem β₀p (ha : L.a ≤ 2) : 0 < L.β₀ := by
  have h₀ : L.x + L.m < L.u - L.r := by unfold m x; linarith only [L.su]
  have ht := mul_lt_mul (L.τm ha) h₀.le (add_pos L.xp L.mp) one_pos.le
  have hu := mul_lt_mul_of_pos_right L.va_one (sub_pos.mpr L.ru)
  have hm := mul_lt_mul_of_pos_right (ht.trans hu) L.xp
  unfold β₀ β Υ
  linarith only [hm]

theorem width : (L.c - L.a) * L.β < L.Υ := by
  have hl := L.length
  have h₁ : L.a * ((L.c - L.a) * L.β - L.Υ) =
      L.a * (L.v - L.a) * (L.u - L.r) * (L.c - L.a) -
      L.r * (L.a - L.r) * (L.c - L.r) * (L.s - L.a) := by
    rw [β,Υ,x,m]
    linear_combination -((L.a - L.r) * (L.c - L.r) * (L.s - L.a)) * L.at_eq
  exact sub_neg.mp (neg_of_mul_neg_right (h₁.trans_lt (sub_neg.mpr hl)) L.ap.le)

theorem short : L.β₀ < (L.s - L.c) * L.β := by
  rw [β₀,x]
  linarith only [L.width]

theorem long :
    (L.c - L.r) * L.β < L.m * (L.v - L.a) * (L.u - L.r) := by
  have he : (L.c - L.r) * L.β = (L.c - L.a) * L.β + L.m * L.β := by rw [m]; ring
  have h₀ : L.Υ + L.m * L.β = L.m * (L.v - L.a) * (L.u - L.r) := by rw [Υ,β]; ring
  linarith only [L.width,he,h₀]

theorem C₀p : 0 < L.C₀ :=
  mul_pos (mul_pos (mul_pos L.rp L.mp) L.va) (sub_pos.mpr L.rs)

theorem T₀p (ha : L.a ≤ 2) : 0 < L.T₀ :=
  mul_pos (mul_pos (sub_pos.mpr L.ru) (add_pos one_pos L.rp))
    (add_pos (mul_pos L.rp L.βp) (L.β₀p ha))

theorem D₀p (ha : L.a ≤ 2) : 0 < L.D₀ :=
  add_pos (mul_pos (mul_pos (sub_pos.mpr L.su) (add_pos (add_pos (by norm_num) L.ap) L.wp))
    (add_pos (mul_pos L.rp L.βp) (L.β₀p ha))) (mul_pos (mul_pos L.vm_pos L.sp) (L.β₀p ha))

theorem J₀p (ha : L.a ≤ 2) : 0 < L.J₀ :=
  pos_of_mul_pos_right ((mul_pos (pow_pos L.Υp 2) (L.D₀p ha)).trans_le (L.static ha).1)
    (L.β₀p ha).le

end Frame

end
end SPR.N9.SplitGain

