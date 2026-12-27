import SPR.N9.Minor.Shift

/-!
# Bounding the high width coefficients by the farthest true root
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem top_price :
    L.a 3 + (1 + 2 * (L.f - L.b) + 2 * (L.w - L.f)) * L.a 4 < L.o - L.v := by
  have hu : L.H₁.coeff 3 = -(L.H₁.coeff 4) * (L.ξ + L.A + L.N₁ + L.o₁) :=
    (L.ok.edge_terms true true).next
  have hd : L.H.coeff 3 = -(L.H.coeff 4) * (L.η + L.B + L.N + L.o) :=
    (L.ok.edge_terms true false).next
  have hb : (L.W.coeff 4 + 1) = L.H₁.coeff 4 := by
    rw [W,Data.W,coeff_sub,L.monic,sub_add_cancel]
  have hc : L.W.coeff 3 = L.η + L.B + L.N + L.o -
      (L.W.coeff 4 + 1) * (L.ξ + L.A + L.N₁ + L.o₁) := by
    rw [hb,show L.W.coeff 3 = L.H₁.coeff 3 - L.H.coeff 3 from coeff_sub ..,
      hu,hd,show L.H.coeff 4 = 1 from L.monic]
    ring
  have ht : 4 * L.b + (1 + 2 * (L.f - L.b) + 2 * (L.w - L.f)) ≤ L.ξ + L.A + L.N₁ + L.o₁ := by
    linarith only [L.bv,L.bξ,L.vA,L.wN₁,L.wo₁]
  rw [L.a₃eq,L.a₄eq,hc]
  linarith only [mul_le_mul_of_nonneg_right ht (L.odd.coeff 4),
    L.ηξ,L.NN₁,L.Bk.trans (L.kw.trans L.wo₁),L.vA]
end Frame

end
end SPR.N9.Minor

