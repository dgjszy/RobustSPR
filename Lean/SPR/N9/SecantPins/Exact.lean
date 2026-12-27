import SPR.N9.SecantPins.Compare

/-!
# A necessary inequality with no weak roots and no free points other than v and y
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def prices :=
  C.v*(left C.ρ C.v + left C.α C.v - 1/C.v + left C.π C.v +
    (left C.π C.v-left C.ξ C.v)) +
  C.π*((right C.k C.π-right C.Y C.π) + (right C.N C.π-right C.O C.π) + toll C)

def funds := C.v*(Middle.slope (E C) C.v + right C.y C.v + 2*right C.δ C.v)

def reserve :=
  (left C.a C.v-left C.ρ C.v) + 2*(left C.b C.v-left C.π C.v) +
    (right C.y C.v-right C.p C.v) + 2*(right C.δ C.v-right C.q C.v)

/-- Exact scaled charge, including the two true-root losses and the crossing toll. -/
theorem sharper : prices C + C.v * reserve C < funds C := by
  obtain ⟨t,ht,he⟩ := crossing C
  have hp := C.zero_u.trans ht.1
  have ha := C.origin.trans C.ωα
  have hπ := (πu C).trans ht.1
  have hξ := C.zero_η.trans C.ηξ
  have hb := (C.bs.trans C.su).trans ht.1
  have h₁ := left_down (C.zpos.trans (C.zr.trans C.ra)) ((au C).trans ht.1) ht.2
  have h₂ := left_down ha ((αu C).trans ht.1) ht.2
  have h₃ := left_down ((πpos C).trans C.πb) hb ht.2
  have h₄ := left_gap hξ (C.ξπ.trans C.πb) hb ht.2
  have h₅ := right_gap (πpos C) hπ (ht.2.trans (C.vd.trans (C.dx.trans C.xk))) C.kY
  have h₆ := right_gap (πpos C) hπ (ht.2.trans (vN C)) (C.Nδ.trans C.δO)
  have h₇ := right_up hp ht.2 (vp C)
  have h₈ := right_up hp ht.2 (vq C)
  have h₉ := slope_up C hp ht.2
  have h₀ : t*(1/t) = C.v*(1/C.v) := by
    rw [mul_one_div,mul_one_div,div_self hp.ne',div_self C.zero_v.ne']
  unfold prices funds reserve
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,penalty_paid C ht,
    mul_lt_mul_of_pos_left (reduced C ht he) hp]

theorem reserve_pos : 0 < reserve C := by
  have ha := sub_pos.mpr (lt_left (ρa C) (av C))
  exact add_pos (add_pos (add_pos ha (mul_pos two_pos (sub_pos.mpr (Bb C))))
    (sub_pos.mpr (pP C))) (mul_pos two_pos (sub_pos.mpr (qQ C)))

theorem necessary : prices C < funds C :=
  (lt_add_of_pos_right _ (mul_pos C.zero_v (reserve_pos C))).trans (sharper C)

end
end SPR.N9.SecantPins
