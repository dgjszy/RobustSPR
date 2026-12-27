import SPR.N9.ComplementDrop.Extend
import SPR.N9.SlopeDrop.Positions

/-!
# Reading the unused parts of each distance-ratio interval

The left endpoint of the top gap may coincide with the cutoff.
The other two gaps remain open.
-/
namespace SPR.N9.SlopeDrop
noncomputable section
open RentDrop

theorem complement_ladder {x y u v g : ℝ}
    (hv : 1 < v) (hu : v < u) (hy : u < y) (hx : y < x) (hg : x ≤ g) :
    Group g (g / (x * u / (y * v))) (1 - 1 / g - (1 / y - 1 / x + (1 / v - 1 / u)))
      (g - 1 - (x - y + (u - v))) := by
  have h := ladder zero_lt_one hv hu hy hx
  have pv := zero_lt_one.trans hv
  have pu := pv.trans hu
  have py := pu.trans hy
  have px := py.trans hx
  rcases hg.eq_or_lt with rfl | hl
  · convert h using 1
    · field_simp
    · ring
    · ring
  convert h.extend hl using 1
  · field_simp
  · ring
  · ring

theorem complement_positions {a b t p q r s : ℝ} (hab : a < b) (ht : b < t)
    (hp : t ≤ p) (hq : p < q) (hr : q < r) (hs : r < s) :
    let R := ratio a b
    Group (R t) (R t / (R p * R r / (R q * R s)))
      (1 - 1 / R t - (b - a) * span a p q r s)
      (R t - 1 - (b - a) * span b p q r s) := by
  have h₁ := ht.trans_le hp
  have h₂ := h₁.trans hq
  have h₃ := h₂.trans hr
  have h₄ := h₃.trans hs
  have hd : ratio a b p ≤ ratio a b t := by
    rcases hp.eq_or_lt with he|he
    · rw [he]
    exact (decrease hab ht he).le
  have hv := complement_ladder (one hab h₄) (decrease hab h₃ hs)
    (decrease hab h₂ hr) (decrease hab h₁ hq) hd
  convert hv using 1
  · rw [earlier_ratio hab h₂,earlier_ratio hab h₁,earlier_ratio hab h₄,earlier_ratio hab h₃]
    unfold span
    ring
  rw [later_ratio h₁,later_ratio h₂,later_ratio h₃,later_ratio h₄]
  unfold span
  ring

end
end SPR.N9.SlopeDrop
