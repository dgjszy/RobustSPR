import SPR.N9.Anchor.Bound
import SPR.N9.Trident.Close

/-!
# Inverse 01233--77, with the physical constant of the even width fixed
-/

namespace SPR.N9.Anchor

noncomputable section

open Normal Ratio Polynomial SPR.General.Loss

/-- The contradiction only uses the marked pins in the inverse chart. -/
theorem impossible (L : Frame) : False := L.exclude

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 8 false && d.marked 7 true &&
    d.marked 6 false && d.twice 5 && d.twice 1
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,h₇⟩ := h
    have hv := raw_valid R hz ht
    obtain ⟨t⟩ := R.marked h₀
    obtain ⟨a⟩ := R.marked h₁
    obtain ⟨c⟩ := R.marked h₂
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice h₃
    obtain ⟨⟨q⟩,⟨p⟩⟩ := R.twice h₇
    apply impossible ⟨_,hv.flip,?_,
      Pin.reverse hv (by decide) (by decide) (rawPin ht t),
      Pin.reverse hv (by decide) (by decide) (rawPin ht a),
      Pin.reverse hv (by decide) (by decide) (rawPin ht c),
      Pin.reverse hv (by decide) (by decide) (rawPin ht u),
      Pin.reverse hv (by decide) (by decide) (rawPin ht v),
      Pin.reverse hv (by decide) (by decide) (rawPin ht p),
      Pin.reverse hv (by decide) (by decide) (rawPin ht q)⟩
    rw [Data.flip_width,coeff_reflect,show revAt 4 0 = 4 by rfl]
    change (width K true).coeff 4 = 0
    rw [width_coeff,dif_neg (by decide)]

def exclusion : Exclusion := Trident.exclusion.merge reciprocal

set_option maxHeartbeats 10000000 in
-- The reciprocal signs and both endpoint flags are included.
theorem count : exclusion.remaining.length = 44 := by decide +kernel

end
end SPR.N9.Anchor

