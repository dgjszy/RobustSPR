import SPR.N8.TailPeak.Conditions

/-!
# Eliminating the final distance by the product inequality
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

namespace Conditions

variable {P : Point} {k : Mode} (H : P.Conditions k)

include H

def finalCost (P : Point) (k : Mode) :=
  U k P.A * ((P.G + (3 - P.e)) * (P.G - P.p₀) + P.G * (P.p₀ - 1))-
    (P.G - g k P.A) * ((12 - 2 * P.e * (P.A + 3)) * (P.G - P.p₀) + 2 * (3 - P.e) * P.G * (P.p₀ - 1))

theorem sixth : g k P.A + U k P.A / 6 < P.G := by
  obtain ⟨he,hv,hh⟩ := P.budget H.up H.cg H.ge H.sg H.high
  have hg := H.sg.trans_le P.sg
  have hp : 0 < P.charge 4 := by unfold charge; linarith only [H.two,he,P.ℓp]
  have hv' : P.V 4 ≤ 6*P.charge 4 := by
    unfold V charge
    linarith only [P.ep,he,H.two,mul_pos P.ep P.ℓp,mul_pos P.ep (sub_pos.mpr P.Ap)]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hh,mul_le_mul_of_nonneg_left hv' (sub_pos.mpr hg).le]

omit H in
theorem chord (hl : P.j * P.t < P.h * P.l) :
    (P.G - P.p₀) * P.ℓ < P.G * (P.p₀ - 1) := by
  have := sub_pos.mpr P.jt
  have := sub_pos.mpr P.ht
  have := sub_pos.mpr P.tl
  unfold G p₀ ℓ
  field_simp
  linarith only [mul_lt_mul_of_pos_left hl P.pos]

theorem last (hl : P.j * P.t < P.h * P.l) : finalCost P k < 0 := by
  obtain ⟨he,hv,hh⟩ := P.budget H.up H.cg H.ge H.sg H.high
  have hg := H.sg.trans_le P.sg
  have hp : 0 < P.charge 4 := by unfold charge; linarith only [H.two,he,P.ℓp]
  have hd := sub_pos.mpr he
  have hv' : P.V 4 ≤ 2*(3-P.e)*P.charge 4 := by
    rw [P.v_eq]
    unfold charge
    linarith only [mul_pos P.ep (show 0 < P.e+2*P.A-1 by linarith only [P.ep,P.Ap]),
      mul_pos hd (show 0 < 2*P.G+2-P.e by linarith only [H.two,he])]
  have ha : U k P.A < (P.G-g k P.A)*2*(3-P.e) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hh,mul_le_mul_of_nonneg_left hv' (sub_pos.mpr hg).le]
  have ht := mul_lt_mul_of_pos_right (chord (P := P) hl) (sub_pos.mpr ha)
  unfold V charge at hh
  unfold finalCost
  linarith only [ht,mul_lt_mul_of_pos_right hh (sub_pos.mpr P.p₀G)]

end Conditions

end Point

end
end SPR.N8.TailPeak
