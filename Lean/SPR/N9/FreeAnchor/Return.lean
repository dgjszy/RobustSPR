import SPR.N9.FreeAnchor.Support

/-!
# The gain at the second true even root and on the entire closed pivot interval
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

/-- Relative to the lower even leading value. False is the upper odd block. -/
def gain0 (b : Bool) := C.lo * C.lead false b / (C.hi * C.lead true false)

def afterPrice (t : ℝ) :=
  (C.h - t) * (C.Y - t) * (C.l - t) * (C.O - t) / ((C.d - t) * (C.j - t) * (C.N - t))

def atLast := (C.q - C.α) / ((C.q - C.c) * (C.q - C.ξ))

theorem gain0_pos (b : Bool) : 0 < C.gain0 b :=
  div_pos (mul_pos C.lop (C.lead_pos _ _)) (mul_pos C.hp (C.lead_pos _ _))

theorem physical_gain (V : View) : V.G = V.unit * V.e * V.C.gain0 false := by
  have hh := V.C.hp
  have h₁ := V.C.lead_pos true true
  have h₂ := V.C.lead_pos true false
  unfold View.G View.gain View.e View.weight gain0
  field_simp

theorem physical_price (V : View) : V.baseGain = V.unit * V.e * V.C.afterPrice V.w := by
  have hu := V.up
  unfold View.baseGain View.Ω View.h View.Y View.l View.O View.d View.j View.N
    View.coord afterPrice
  field_simp

theorem physical_modulus (V : View) : V.unit * V.modulus V.q = V.C.atLast := by
  have hu := V.up
  unfold View.modulus View.q View.α View.c View.ξ View.coord atLast
  simp only [← mul_sub]
  field_simp
  ring

theorem physical_offset (V : View) :
    V.offset = V.unit * (V.w - V.C.α + V.C.rootDiff V.w * V.C.atLast) := by
  have he := on_view V V.w
  rw [V.at_w] at he
  rw [View.offset,he,← physical_modulus V]
  unfold View.α View.coord
  ring

/-- No actual contact at w is needed. -/
theorem anchor {w : ℝ} (h₁ : C.ξ ≤ w) (h₂ : w ≤ C.i) :
    C.afterPrice w * (w - C.α + C.rootDiff w * C.atLast) < C.gain0 false * w := by
  let V : View := ⟨C,w,h₁,h₂⟩
  have h := V.lower_gain
  rw [physical_gain,physical_price,physical_offset] at h
  have hh : 0 < V.unit * V.e * V.unit := mul_pos (mul_pos V.up V.ep) V.up
  apply lt_of_mul_lt_mul_left _ hh.le
  change V.unit * V.e * V.unit * (V.C.afterPrice V.w * (V.w - V.C.α + V.C.rootDiff V.w * V.C.atLast)) <
    V.unit * V.e * V.unit * (V.C.gain0 false * V.w)
  unfold View.τ at h
  linarith only [h]

theorem even_gain : C.afterPrice C.i * (C.i - C.α) < C.gain0 false * C.i := by
  let V := C.evenView
  have h := V.at_even V.at_w
  rw [physical_gain,physical_price] at h
  have hh : 0 < V.unit * V.e * V.unit := mul_pos (mul_pos V.up V.ep) V.up
  apply lt_of_mul_lt_mul_left _ hh.le
  change V.unit * V.e * V.unit * (V.C.afterPrice V.w * (V.w - V.C.α)) <
    V.unit * V.e * V.unit * (V.C.gain0 false * V.w)
  unfold View.α View.coord View.τ at h
  linarith only [h]

end SPR.N9.FreePin.Layout
end
