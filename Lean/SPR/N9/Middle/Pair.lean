import SPR.N9.Middle.Read
import SPR.N9.Middle.Ratio
import SPR.N9.Middle.Arc

/-!
# Contradict the twelve signs in the two actual endpoint choices
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

theorem price_neg {n d T R F Z C : ℝ} (w : P.Window n d T)
    (hz : 0 < P.mZ R) {l : Bool} (hc : P.cheap P.factor3 (P.mLeft l) (P.mZ R) (P.mC R))
    (hf : 0 < F) (he : Z = P.mz R * F) (hk : C = P.mc R * F) :
    Middle.price P.x P.mB P.mU P.mM P.my n d (P.ml l) F Z C < 0 := by
  have hu := mul_lt_mul_of_pos_right (P.mCost w hz hc)
    (mul_pos (mul_pos w.dial.gp P.mQuot_pos) hf)
  unfold Middle.price
  rw [he,hk,w.dial.geo]
  change P.mG T * g₁ P.mB P.mU n d * d * _ *
    ((P.x + P.ml l) * P.mQuot + P.mDen) - n * _ * _ * P.mQuot * _ * _ < 0
  rw [← P.mDiv]
  linarith only [hu]

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem impossible_pair {n d T R : ℝ} (w : P.Window n d T) (h : P.Span R)
    (hz : P.mZ R ≤ P.quietZ P.Y) (e : Bool)
    (he : P.Dial (if e then 1 else n) (if e then 1 else d) R) : False := by
  obtain ⟨l,hc⟩ := g.mCheap h hz
  obtain ⟨a,c,ha,hc',ht⟩ := w.pass e l
  have hp := P.price_neg w (g.mZ_pos h) hc he.Fp he.Zn he.Cn
  have hu := g.angle_neg h hz he.Fp he.Zn he.Cn
  have hx : 0 < (if l then 1 else P.x) := by split <;> first | exact one_pos | exact P.xp
  have hb := mul_neg_of_pos_of_neg (mul_pos he.jp ha) hp
  have hd := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_pos hx w.dp).le hc') hu.le
  norm_num only [Middle.total,Cross.Cone.N,Nat.cast_one,Nat.cast_zero] at ht
  exact (add_neg_of_neg_of_nonpos hb hd).not_ge ht

/-- No scalar test data survive all three scale regimes. -/
theorem impossible : False := by
  obtain ⟨n,d,T,w⟩ := g.mWindow
  rcases P.mEndpoint w.one with h|h
  · exact g.impossible_pair w w.span h false w.dial
  exact g.impossible_pair w P.startSpan h true P.dial_one
end Ridge


theorem Tests.impossible {P : Data} (g : P.Tests) : False := g.ridge.impossible

end
end SPR.N9.Plane.Data
