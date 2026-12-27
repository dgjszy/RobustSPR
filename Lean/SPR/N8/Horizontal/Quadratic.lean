import SPR.N8.Horizontal.Projection
import SPR.N8.Twin.Chords
import SPR.N8.Infinity.Transform

/-!
# A residual quadratic in the common coordinate

No assumption about complex roots is needed. The mixed coefficient is
the polarization of the two pole values.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


open Twin Infinity

def mixed (B : Pair) (c d : ℝ) := c*d-B.m*(c+d)+B.p

def quadAt (m e y z : ℝ) := y^2+2*m*y*z+e^2*z^2

structure Image (B : Pair) (c d m e : ℝ) : Prop where
  dp : 0 < B.val d
  ep : 0 < e
  mx : m*B.val d = mixed B c d
  sq : e^2*B.val d = B.val c

theorem image (B : Pair) {c d : ℝ} (hc : 0 < B.val c) (hd : 0 < B.val d) :
    ∃ m e, Image B c d m e := by
  refine ⟨mixed B c d/B.val d,Real.sqrt (B.val c/B.val d),hd,
    Real.sqrt_pos.mpr (div_pos hc hd),div_mul_cancel₀ _ hd.ne',?_⟩
  rw [Real.sq_sqrt (div_pos hc hd).le,div_mul_cancel₀ _ hd.ne']

namespace Image
variable {B : Pair} {c d m e : ℝ} (h : Image B c d m e)

include h in
theorem form {y z s : ℝ} (he : y + s * z ≠ 0) :
    Form (y + s * z) 2 (B.val (node c d s y z)) (B.val d) (quadAt m e y (s * z)) := by
  have hm := h.mx
  have hn := h.sq
  have h₁ : (y+s*z)^2*B.val (node c d s y z) =
      B.val d*y^2 + 2*mixed B c d*y*(s*z)+B.val c*(s*z)^2 := by
    unfold Pair.val quad node mixed
    field_simp
    ring
  rw [Form,h₁,← hm,← hn,quadAt]
  ring

include h in
theorem middle : (m - 1) * B.val d = (d - c) * (B.m - d) := by
  rw [sub_mul,h.mx,one_mul]
  unfold mixed Pair.val quad
  ring

end Image

end
end SPR.N8.Horizontal
