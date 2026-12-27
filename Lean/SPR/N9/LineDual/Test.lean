import SPR.N9.LineDual.Scalar
import SPR.N9.SixthLine.Late

/-!
# The first two differences alone pay for an arbitrary shape

Only the multiplier b is required to belong to the Newton cone.
-/
namespace SPR.N9.LineDual
noncomputable section
open Polynomial PinCone Filter Topology Set FreePin.Layout

/-- A scalar certificate tested before the multiplier is restored. -/
structure Cut (A B σ d H c R : ℝ) : Prop where
  sign : slope A B d H c ≤ 0
  first : level A B σ d H c * R ≤ slope A B d H c
  second : level A B σ d H c * R ^ 2 + top A d H c ≤ 2 * slope A B d H c * R

variable {x v j h c R σ : ℝ} {L : ℝ[X]} {f b : ℝ → ℝ}

theorem linear (hl : L.natDegree ≤ 2) (hv : v ∈ Ioo 0 j) (hx : x ∈ Ioo 0 j)
    (hu : v < x) (hh : x < h) (hc : Cone 0 j b)
    (hd : HasDerivAt f (f x * σ) x) (ha : 0 < f x) (hb : 0 ≤ f v)
    (hz : L.eval x = (h - x) * (f x * b x))
    (hn : ∀ᶠ t in 𝓝 x, (h - t) * (f t * b t) ≤ L.eval t)
    (hi : c * L.eval h < L.eval v - (h - v) * (f v * b v)) :
    0 < level (f x) (f v) σ (x - v) (h - x) c * L.eval x +
      slope (f x) (f v) (x - v) (h - x) c * L.derivative.eval x +
      top (f x) (x - v) (h - x) c * L.coeff 2 := by
  obtain ⟨e, he, _, ht⟩ := SixthLine.tangent hc hv hx
  have hg := SixthLine.contact (hd.mul he) hz hn
  refine cancel ha hb (sub_pos.mpr hu) (sub_pos.mpr hh) (w := b v) ?_ hz hg ?_
  · linarith only [ht]
  rw [exact_quadratic hl x h, exact_quadratic hl x v] at hi
  linarith only [hi]

theorem reject (hl : L.natDegree ≤ 2) (hv : v ∈ Ioo 0 j) (hx : x ∈ Ioo 0 j)
    (hu : v < x) (hh : x < h) (hc : Cone 0 j b)
    (hd : HasDerivAt f (f x * σ) x) (ha : 0 < f x) (hb : 0 ≤ f v)
    (hz : L.eval x = (h - x) * (f x * b x))
    (hn : ∀ᶠ t in 𝓝 x, (h - t) * (f t * b t) ≤ L.eval t)
    (hi : c * L.eval h < L.eval v - (h - v) * (f v * b v))
    (hr : 0 < R) (hk : 0 ≤ L.coeff 2) (he : L.coeff 2 * R ^ 2 ≤ L.eval x)
    (hp : 0 ≤ L.eval (x + R)) (ht : Cut (f x) (f v) σ (x - v) (h - x) c R) : False := by
  have hj := linear hl hv hx hu hh hc hd ha hb hz hn hi
  rw [exact_quadratic hl x (x + R), add_sub_cancel_left] at hp
  exact eliminate hr hk he hp hj ht.sign ht.first ht.second

end
end SPR.N9.LineDual
