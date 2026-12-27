import SPR.N9.SplitGain.Floor

/-!
# One decreasing price for the pole comparison and the first two marks
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


def price (t : ℝ) := (L.v - t) * L.J t

variable {x y : ℝ}

theorem price_pos (hx : x < L.v) : 0 < L.price x :=
  mul_pos (sub_pos.mpr hx) (L.J_pos (hx.trans L.vd))

theorem ratio_drop {p q : ℝ} (h : x < y) (hy : y < p) (hp : p < q) :
    (p - y) / (q - y) < (p - x) / (q - x) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hy.trans hp)) (sub_pos.mpr (h.trans (hy.trans hp)))]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hp)]

theorem price_drop (h : L.r < x) (hx : x < L.v) : L.price x < L.price L.r := by
  have aux (t : ℝ) : L.price t = (L.v - t) / (L.d - t) * (L.k - t) * (L.h - t) := by
    rw [price,J]
    ring
  rw [aux,aux]
  have h₁ := sub_pos.mpr (hx.trans L.vk)
  have h₂ := sub_pos.mpr (hx.trans L.vh)
  have h₃ := sub_pos.mpr (L.rv.trans L.vk)
  have h₄ := div_pos (sub_pos.mpr L.rv) (sub_pos.mpr (L.rv.trans L.vd))
  exact mul_lt_mul (mul_lt_mul (ratio_drop h hx L.vd)
    (sub_lt_sub_left h L.k).le h₁ h₄.le) (sub_lt_sub_left h L.h).le h₂ (mul_pos h₄ h₃).le

theorem length :
    L.a * (L.v - L.a) * (L.u - L.r) * (L.c - L.a) <
      L.r * (L.a - L.r) * (L.c - L.r) * (L.s - L.a) := by
  have h₁ := L.floor.trans L.ceiling
  have h₂ := L.price_drop L.ra (L.au.trans L.uv)
  rw [price,price] at h₂
  have ha := L.ap
  have hr := L.rp
  have hc := sub_pos.mpr L.ac
  have ht := sub_pos.mpr L.rc
  field_simp at h₁
  apply lt_of_mul_lt_mul_right _ (L.J_pos L.ad).le
  have hc' := mul_pos (mul_pos ha (sub_pos.mpr L.ru)) hc
  linarith only [h₁,mul_lt_mul_of_pos_right h₂ hc']

theorem mixture :
    L.Z L.v * (L.s * (L.s - L.c)) <
      L.Ps * ((L.s - L.r) * (L.s + L.r - L.c)) := by
  have hr := L.rp
  have hs := L.rp.trans L.rs
  have h₁ := sub_pos.mpr L.rs
  have h₂ := sub_pos.mpr L.rv
  have h₃ := sub_pos.mpr L.sv
  have he : L.Pr * (L.s * (L.s - L.c)) < L.Ps * (L.r * (L.c - L.r)) := by
    have hp : L.Pr = L.r * (L.c - L.r) / (L.s - L.r) / L.price L.r := by
      have h₄ := sub_pos.mpr (L.rv.trans L.vd)
      rw [Pr,SplitGain.low,ψ,price,J]
      field_simp
    have hq : L.Ps = L.s * (L.s - L.c) / (L.s - L.r) / L.price L.s := by
      have h₄ := sub_pos.mpr (L.sv.trans L.vd)
      rw [Ps,second,ψ,price,J]
      field_simp
    have h₄ := sub_pos.mpr L.rc
    have h₅ := sub_pos.mpr L.cs
    have hp' := L.price_pos L.rv
    have hq' := L.price_pos L.sv
    rw [hp,hq]
    field_simp
    exact L.price_drop L.rs L.sv
  linarith only [he,mul_lt_mul_of_pos_right L.residues.1 (mul_pos hs (sub_pos.mpr L.cs))]

end Frame

end
end SPR.N9.SplitGain

