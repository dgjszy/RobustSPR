import SPR.N9.Span45.Normalized

/-!
# Remove the third lower even root by monotonicity on the open interval
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

/-- Normalized cost not already paid for by both true even readings. -/
def rem := 1 - L.fee / (1+L.right L.p)

def distance (t : ℝ) := (L.right L.d - L.right t) / (1+L.right L.d)

theorem length_gap : L.distance L.k < L.rem := by
  have hp := add_pos one_pos (L.rplus L.vp)
  have hd := add_pos one_pos (L.rplus L.vd)
  unfold distance rem
  field_simp
  linarith only [L.fee_cap]

theorem inside_gap {t : ℝ} (h : L.d < t) : 0 < L.distance t ∧ L.distance t < 1 := by
  have hd := add_pos one_pos (L.rplus L.vd)
  refine ⟨div_pos (sub_pos.mpr (L.rmono L.vd h)) hd, (div_lt_one hd).mpr ?_⟩
  linarith only [L.rplus (L.vd.trans h)]

theorem rem_pos : 0 < L.rem :=
  (L.inside_gap (L.dx.trans L.xk)).1.trans L.length_gap

theorem scaled (h : L.k < L.h) :
    L.right L.d * (L.distance L.h - L.distance L.k)^2 * (1-L.rem) <
    4 * (2+L.right L.d) * L.distance L.h * L.distance L.k * (1-L.distance L.k) := by
  have hp := add_pos one_pos (L.rplus L.vp)
  have hd := add_pos one_pos (L.rplus L.vd)
  unfold distance rem
  field_simp
  linarith only [L.normalized h]

end
end SPR.N9.Across45.Layout
