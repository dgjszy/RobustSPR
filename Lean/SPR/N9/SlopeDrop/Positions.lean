import SPR.N9.SlopeDrop.Ladder

/-!
# Ratios and reciprocal distances for one group of four roots
-/
namespace SPR.N9.SlopeDrop
noncomputable section
open RentDrop

def span (t p q r s : ℝ) := 1 / (p - t) - 1 / (q - t) + (1 / (r - t) - 1 / (s - t))

theorem earlier_ratio {a b t : ℝ} (hab : a < b) (ht : b < t) :
    1 / ratio a b t = 1 - (b - a) * (1 / (t - a)) := by
  have hu := sub_pos.mpr ht
  have hv := sub_pos.mpr (hab.trans ht)
  unfold ratio
  field_simp
  ring

theorem later_ratio {a b t : ℝ} (ht : b < t) :
    ratio a b t = 1 + (b - a) * (1 / (t - b)) := by
  have hu := sub_pos.mpr ht
  unfold ratio
  field_simp
  ring

theorem positions {a b t p q r s : ℝ} (hab : a < b) (ht : b < t)
    (hp : t < p) (hq : p < q) (hr : q < r) (hs : r < s) :
    let R := ratio a b
    Group (R t) (R p * R r / (R q * R s)) ((b - a) * span a p q r s)
      ((b - a) * span b p q r s) := by
  have h₁ := ht.trans hp
  have h₂ := h₁.trans hq
  have h₃ := h₂.trans hr
  have h₄ := h₃.trans hs
  have hu := ladder (pos hab h₄) (decrease hab h₃ hs)
    (decrease hab h₂ hr) (decrease hab h₁ hq) (decrease hab ht hp)
  convert hu using 1
  · rw [earlier_ratio hab h₂,earlier_ratio hab h₁,earlier_ratio hab h₄,earlier_ratio hab h₃]
    unfold span
    ring
  rw [later_ratio h₁,later_ratio h₂,later_ratio h₃,later_ratio h₄]
  unfold span
  ring

end
end SPR.N9.SlopeDrop
