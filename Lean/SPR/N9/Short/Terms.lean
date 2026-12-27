import SPR.N9.Short.Contact
import SPR.N9.Short.Square
import SPR.N9.Pole.Advance

/-!
# The two leading readings at the same scale, including a degree loss
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable (L : Layout 5)


open Quintic

def charge (i : ℕ) := -((L.D.P true).coeff 3) * L.W.coeff i

theorem charge_nn (i : ℕ) : 0 ≤ L.charge i :=
  mul_nonneg (neg_nonneg.mpr L.neg.le) (L.valid.widths _ _)

theorem difference_terms :
    Terms (X * L.D.P true * L.W) 7 (-L.charge 4)
      (L.charge 4 * (L.c + L.d + L.j) - L.charge 3) := by
  have hh : Terms L.W 3 (L.W.coeff 4) (L.W.coeff 3) := ⟨L.W_degree,rfl,rfl⟩
  have he := ((((hh.times 0).times L.c).times L.d).times L.j).scale ((L.D.P true).coeff 3)
  rw [L.valid.cubic]
  unfold charge c d j
  unfold c d j at he
  rw [map_zero,sub_zero] at he
  convert he using 1 <;> ring

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem terms :
    Terms L.Q 7 (p.coeff 4) (p.coeff 3 - 2 * (L.u + L.v) * p.coeff 4) := by
  have hh : Terms p 3 (p.coeff 4) (p.coeff 3) := ⟨h.sheet.degree,rfl,rfl⟩
  have he := (((hh.times L.u).times L.v).times L.u).times L.v
  rw [h.factor]
  convert he using 1 <;> ring

theorem top : p.coeff 4 = L.intercept - L.charge 4 := by
  have h₀ := L.R_eq
  have hf := L.square_terms
  rw [← h₀] at hf
  have ht := hf.top
  rw [coeff_sub,h.terms.top,L.difference_terms.top] at ht
  linarith only [ht]

theorem seventh :
    p.coeff 3 + 2 * (L.a + L.y) * p.coeff 4 + 2 * (L.b + L.x - L.u - L.v) * p.coeff 4 =
      L.charge 4 * (L.c + L.d + L.j - 2 * (L.a + L.b + L.x + L.y)) - L.charge 3 := by
  have hh := L.square_terms.next
  rw [← L.R_eq,coeff_sub,h.terms.next,L.difference_terms.next, h.top] at hh
  rw [h.top]
  linarith only [hh]

theorem drop : p.coeff 5 = 0 :=
  coeff_eq_zero_of_natDegree_lt (h.sheet.degree.trans_lt (by decide))

end Residual

end
end SPR.N9.Short.Layout

