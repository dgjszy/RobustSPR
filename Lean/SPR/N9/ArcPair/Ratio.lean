import SPR.N9.ArcPair.Blocks
import SPR.N9.ArcPair.Bridge
import SPR.N9.ArcPair.Late

/-!
# The two interlaced pairs in the terminal equation
-/
namespace SPR.N9.ArcPair
noncomputable section

def weak (c d r s t : ℝ) := t * (t - d) * (t - c) / ((t - r) * (t - s))
def lower (ξ K ρ π t : ℝ) := (t - K) * (t - ξ) / ((t - ρ) * (t - π))
def late (h γ j l t : ℝ) := arc (l - j) (j - h) (j - γ) (t - j)

variable {c d r s p q ξ K ρ π h γ j l : ℝ}

theorem weak_support (hr : 0 < r) (hc : r < c) (hs : c < s) (hd : s < d)
    (hp : d < p) (hq : p < q) : Supported p q (weak c d r s) := by
  have he (t : ℝ) : t * (t - d) = (t - 0) * (t - d) := by rw [sub_zero]
  unfold weak
  simp_rw [he]
  exact split (f := fun t => (t - 0) * (t - d)) hc hs (hd.trans hp) hq
    (double hr (hc.trans (hs.trans hd)) hp hq)
    (double (hr.trans (hc.trans hs)) hd hp hq)

theorem lower_support (hr : ρ < ξ) (hc : ξ < π) (hs : π < K) (hp : K < p)
    (hq : p < q) : Supported p q (lower ξ K ρ π) :=
  split (f := fun t => t - K) hr hc (hs.trans hp) hq
    (simple (hr.trans (hc.trans hs)) hp hq) (simple hs hp hq)

theorem rate (hq : j < q) :
    HasDerivAt (late h γ j l) (slope (l - j) (j - h) (j - γ) (q - j)) q := by
  simpa only [late, Function.comp_def, mul_one] using!
    (jet (Z := l - j) (H := j - h) (G := j - γ) (sub_pos.mpr hq)).comp q
      ((hasDerivAt_id' q).sub_const j)

end
end SPR.N9.ArcPair
