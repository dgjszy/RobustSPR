import SPR.N9.BodyTangent.Product
import SPR.N9.BodyTangent.Values
import SPR.N8.Fourth.Contact

/-!
# The derivative of the actual quartic after two double zeros

Only the ordinary contact inequality near v is used. Extra roots or
higher multiplicity at either contact do not change the calculation.
-/
namespace SPR.N9.BodyTangent.Frame
noncomputable section
open Polynomial SPR.N8 Fourth Filter Topology

variable (P : Frame) {W H : ℝ[X]} {b : ℝ}

theorem high (hw : Middle.Width W) (hb : 0 < b)
    (hv : P.reading H W b P.v) : 0 < H.eval P.v := by
  have hp := mul_pos (mul_pos hb (P.num_pos (P.cu.trans P.uv) P.vd)) (hw.pos _ P.vp)
  rw [← show P.denominator P.v * H.eval P.v = _ from hv] at hp
  exact pos_of_mul_pos_right hp (P.denom_pos (P.zu.trans P.uv) P.vx).le

theorem pin_rate (hw : Middle.Width W) (hb : 0 < b)
    (hv : P.reading H W b P.v)
    (hn : ∀ᶠ y in 𝓝 P.v, b * P.numerator y * W.eval y ≤ P.denominator y * H.eval y) :
    P.v * Middle.slope H P.v = P.A - P.B + mean W P.v := by
  have hh := P.high hw hb hv
  have ha : Rate P.v (fun t => H.eval t) (Middle.slope H P.v) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ hh.ne']
    exact H.hasDerivAt _
  have he : Rate P.v (fun t => W.eval t) (Middle.slope W P.v) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (hw.pos _ P.vp).ne']
    exact W.hasDerivAt _
  have hd := (Rate.linear (P.zu.trans P.uv).ne').mul (Rate.linear P.vx.ne)
  have h₁ := hd.square.mul ha
  have h₂ := ((Rate.constant b).mul (((Rate.linear (P.cu.trans P.uv).ne').mul
    (Rate.linear P.vd.ne)).mul (Rate.linear P.vj.ne))).mul he
  let f (t : ℝ) := P.denominator t * H.eval t
  let g (t : ℝ) := b * ((P.c - t) * (P.d - t) * (P.j - t)) * W.eval t
  have hg (t) : g t = -(b * P.numerator t * W.eval t) := by
    unfold g numerator
    ring
  have hz : f P.v + g P.v = 0 := by
    rw [hg,← sub_eq_add_neg]
    exact sub_eq_zero.mpr hv
  have hm : IsLocalMin (fun t => f t + g t) P.v := by
    filter_upwards [hn] with t ht
    change f P.v + g P.v ≤ f t + g t
    rw [hz, hg,← sub_eq_add_neg]
    exact sub_nonneg.mpr ht
  have hp : 0 < f P.v := mul_pos (P.denom_pos (P.zu.trans P.uv) P.vx) hh
  have hi := Rate.equal h₁ h₂ hm hz hp
  have neg (a : ℝ) : 1 / (P.v - a) = -(1 / (a - P.v)) := by rw [← div_neg, neg_sub]
  rw [neg P.x, neg P.d, neg P.j] at hi
  unfold A B mean
  simp only [← mul_one_div P.v]
  linear_combination P.v * hi

end
end SPR.N9.BodyTangent.Frame
