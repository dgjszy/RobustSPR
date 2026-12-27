import SPR.N9.SixthLine.Shape
import SPR.N9.SixthLine.Quadratic
import SPR.N9.SixthLine.Support

/-!
# A supporting line for the remaining two weak roots

The unused factors form a positive cone and the quadratic cancels.
-/
namespace SPR.N9.SixthLine
noncomputable section
open Set Filter Topology Polynomial

variable {v x h r s j a b m l k : ℝ} {L E : ℝ[X]}

def combined (r s j a b m k l : ℝ) (E : ℝ[X]) (t : ℝ) :=
  shape r s j a b m t * multiplier k j l E t

theorem reduction (hl : L.natDegree ≤ 2) (hv : 0 < v) (hu : v < x) (hh : x < h)
    (hr : r < v) (hs : s < v) (hj : x < j) (ha : a < v) (hb : b < v)
    (hm : x < m) (hk : 0 ≤ k) (he : j ≤ l) (hw : ∀ i, 0 ≤ E.coeff i)
    (hg : Supports r s j a b m v x)
    (hz : L.eval x = (h - x) * combined r s j a b m k l E x)
    (hn : ∀ᶠ t in 𝓝 x, (h - t) * combined r s j a b m k l E t ≤ L.eval t) :
    (L.eval v - (h - v) * combined r s j a b m k l E v) * (h - x) ^ 2 ≤
      L.eval h * (x - v) ^ 2 := by
  have hd := shape_rate (hr.trans hu) (hs.trans hu) hj (ha.trans hu) (hb.trans hu) hm
  have hp := shape_pos hr hs (hu.trans hj) ha hb (hu.trans hm)
  obtain ⟨_, h₁, h₂⟩ := transfer (multiplier_mem hk he hw) ⟨hv, hu.trans hj⟩
    ⟨hv.trans hu, hj⟩ hu hd hp.le hg.1 hg.2
  exact compare hl (hu.trans hh) hz hn h₁ h₂

theorem factor (hh : h < j) (ht : v ≤ h) (ha : a < v) (hb : b < v) (hm : h < m) :
    square a b m v * ((h - v) * combined r s j a b m k l E v) =
      k * ((v - r) * (v - s) * (v - h) * (v - l)) * E.eval v := by
  have hp := (square_pos ha hb (ht.trans_lt hm)).ne'
  have hj := (sub_pos.mpr (ht.trans_lt hh)).ne'
  unfold combined multiplier shape
  field_simp
  ring

end
end SPR.N9.SixthLine
