import SPR.N9.Residues.Jet

/-!
# Endpoint comparison for a sum of reciprocal charges
-/
namespace SPR.N9.Residues
noncomputable section

/-- A charge whose reciprocal decreases at speed at most one between these two points. -/
structure Charge (t u a b : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  cost : b - a ≤ (u - t) * a * b

namespace Charge
variable {a b c d t u e : ℝ}

theorem at_root (ht : t ≤ u) (h : u < e) :
    Charge t u (rate t e) (rate u e) := by
  have he := sub_pos.mpr h
  have hf := sub_pos.mpr (ht.trans_lt h)
  unfold rate
  refine ⟨one_div_pos.mpr hf, one_div_pos.mpr he, le_of_eq ?_⟩
  field_simp
  ring

theorem add (ht : t ≤ u) (h : Charge t u a b) (k : Charge t u c d) :
    Charge t u (a+c) (b+d) := by
  refine ⟨add_pos h.left k.left, add_pos h.right k.right, ?_⟩
  linarith only [h.cost,k.cost,mul_nonneg (sub_nonneg.mpr ht)
    (add_pos (mul_pos h.left k.right) (mul_pos k.left h.right)).le]

theorem smul (ht : t ≤ u) (h : Charge t u a b) {w : ℝ} (hw : 1 ≤ w) :
    Charge t u (w*a) (w*b) := by
  have hp : 0 < w := zero_lt_one.trans_le hw
  refine ⟨mul_pos hp h.left,mul_pos hp h.right,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.cost hp.le,
    mul_nonneg (sub_nonneg.mpr hw) (mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr ht)
      (mul_pos h.left h.right).le))]

theorem transport (h : Charge t u a b) : t + 1 / a ≤ u + 1 / b := by
  have := h.left
  have := h.right
  field_simp
  linarith only [h.cost]

end Charge

end
end SPR.N9.Residues
