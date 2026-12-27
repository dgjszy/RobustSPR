import SPR.N9.Narrow.Ledger

/-!
# Affineness of the entire second-mark correction on one positive coordinate
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


variable {x y : ℝ}

theorem add_entry (P : Triple) (hx : x ≤ S.V) :
    S.assess (P * S.entry x) = S.assess P + S.cost S.f₀ x - x * (S.tax * S.B * P.rate * P.mul) := by
  have he : hat S.B x * S.fac x = x := div_mul_cancel₀ _ (S.fac_pos hx).ne'
  have hp : (1 + S.B * (P.rate + hat S.B x)) * (P.mul * S.fac x) =
      (1 + S.B * P.rate) * P.mul - S.B ^ 2 * x * P.rate * P.mul := by
    unfold fac at *
    linear_combination S.B * P.mul * he
  simp only [assess,Triple.fee_prod,Triple.mul_prod,Triple.rate_prod,entry,hp]
  have hb := S.Bp.ne'
  field_simp [hb]
  ring

theorem slide (P : Triple) (hy : y ≤ x) (hx : x ≤ S.V)
    (hl : 0 ≤ S.assess (P * S.entry y)) (hu : 0 ≤ S.assess (P * S.entry S.V)) :
    0 ≤ S.assess (P * S.entry x) := by
  rcases hy.eq_or_lt with h|h
  · rwa [← h]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (h.trans_le hx))
  have he := mul_nonneg (sub_nonneg.mpr hx) hl
  have hd := mul_nonneg (sub_nonneg.mpr h.le) hu
  rw [S.add_entry P (hy.trans hx)] at he
  rw [S.add_entry P le_rfl] at hd
  rw [S.add_entry P hx]
  linarith only [he,hd,S.chord S.f₀V hy hx]

theorem entry_test (P : Triple) (hn : 0 ≤ x) (hx : x ≤ S.V)
    (hl : 0 ≤ S.assess P) (hu : 0 ≤ S.assess (P * S.entry S.V)) :
    0 ≤ S.assess (P * S.entry x) := by
  apply S.slide P hn hx _ hu
  rwa [S.entry_zero,mul_one]

theorem pair_test (P : Triple) (hn : 0 ≤ y) (hy : y ≤ x) (hx : x ≤ S.V)
    (h : ∀ v, 0 ≤ v → v ≤ S.V → 0 ≤ S.assess (P * S.pairedAt v)) :
    0 ≤ S.assess (P * S.part x y) := by
  let Q : Triple := ⟨-S.cost S.f₀ y,(S.fac y)⁻¹,-hat S.B y⟩
  have eq (z : ℝ) : S.part z y = Q * S.entry z := by
    ext <;> simp [Q,part,entry,sub_eq_add_neg,div_eq_mul_inv,add_comm,mul_comm]
  have hl := h S.V S.Vp.le le_rfl
  have hu := h y hn (hy.trans hx)
  rw [pairedAt,S.part_self le_rfl] at hl
  rw [pairedAt,eq,← mul_assoc] at hu
  rw [eq,← mul_assoc]
  apply S.slide _ hy hx _ hu
  rwa [mul_assoc,← eq,S.part_self (hy.trans hx)]

end Site

end
end SPR.N9.Billing

