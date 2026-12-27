import SPR.N8.Tail56.Contact

/-!
# The height at the weak even root and the mean exponent of E
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

def height (B : Data) := B.m/B.h-1

theorem height_pos (B : Data) : 0 < height B :=
  sub_pos.mpr ((one_lt_div B.hpos).mpr B.hm)

theorem invHeight (B : Data) (h : Touch B false) :
    w B / (1 - w B) + eta B + 2 * B.y / (B.m - B.y) + B.m * B.L.rate B.m - 1 < 1 / height B := by
  have h₀ := B.pm'
  have ht := B.τx.trans B.xm
  have hx := sub_pos.mpr B.xm
  have hh := sub_pos.mpr B.hm
  have hv := sub_pos.mpr B.ml
  have ha := div_lt_div_of_pos_left h₀ hx (sub_lt_sub_left (B.ra.trans B.ax) B.m)
  have hb := div_lt_div_of_pos_left h₀ hx (sub_lt_sub_left (B.sv.trans B.vx) B.m)
  have hc : 1 < B.m/(B.m-B.τ) :=
    (one_lt_div (sub_pos.mpr ht)).mpr (sub_lt_self _ B.τp)
  have hd : B.m/(B.m-B.y) = 1+B.y/(B.m-B.y) := by
    have := sub_pos.mpr B.ym
    field_simp
    ring
  have he : B.m/(B.m-B.h) = 1+1/height B := by
    have := B.hpos
    unfold height
    field_simp
    ring
  have hf : w B/(1-w B) = B.m/(B.l-B.m) := by
    have := B.lpos
    unfold w
    field_simp
  have eq := congrArg (fun t => B.m*t) (logEquation B h)
  dsimp only at eq
  rw [← neg_sub B.l B.m,div_neg] at eq
  rw [hf,eta]
  simp only [div_eq_mul_inv] at he ha hb hc hd eq ⊢
  linarith only [eq,he,ha,hb,hc,hd]

end
end SPR.N8.Tail56
