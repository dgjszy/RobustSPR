import SPR.N9.RatioCost.Secants
import SPR.N9.RatioCost.Radius

/-!
# The fourth price falls under the product-preserving root substitution
-/
namespace SPR.N9.RatioCost
noncomputable section

def Cap.cost (P : Cap) (v : ℝ) := (1 - v * (P.b - P.e)) / P.m

theorem Cap.cost_pos (P : Cap) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < P.cost v := by
  have hu := mul_le_of_le_one_left P.bp.le hv'
  have he := mul_nonneg hv P.ep.le
  exact div_pos (by linarith only [hu,he,P.lt,P.p1]) P.pos

namespace Chart
open Finite
variable (C : Chart) {B H x v : ℝ}
def shorten (h₁ : C.b < x) (h₂ : x < C.p) : Chart :=
  ⟨C.b,x,C.δ,C.bp,h₁,h₂.trans C.p1,C.dp⟩

theorem radius_eq (hb : 0 ≤ B) (hb' : B ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hx : 0 < x) (hx' : x < 1) :
    (C.model B H x - 1) * radius B H C.δ x 4 = x := by
  have hp := pos_prod hb' hh' hx hx'
  have he := (radius_rel hx hx' hb hb' hh hh' C.dp.le 4).2
  unfold model term rise
  field_simp
  linarith only [he]

/-- The affine argument x is 1/X, to the left of p = 1/P. -/
theorem move (hb : 0 ≤ B) (hb' : B ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (h₁ : C.b < x) (h₂ : x < C.p) :
    ((C.shorten h₁ h₂).cap hb hb' hh hh').cost v / (x⁻¹ - v) ≤
      (C.cap hb hb' hh hh').cost v / (C.p⁻¹ - v) := by
  have h := chain_radius C.bp h₁ h₂ C.p1 hb hb' hh hh' C.dp.le 4
  have hl := C.radius_eq hb hb' hh hh' C.bp C.b1
  have hm := C.radius_eq hb hb' hh hh' (C.bp.trans h₁) (h₂.trans C.p1)
  have hr := C.radius_eq hb hb' hh hh' C.pp C.p1
  have hg : Pair C.b C.p (radius B H C.δ C.b 4) (radius B H C.δ C.p 4) :=
    ⟨C.bp,C.lt,C.p1,h.right.sp,h.right.sr.trans h.left.sr,h.left.lip.trans h.right.lip⟩
  exact (ratio ((C.shorten h₁ h₂).cap hb hb' hh hh') h.left hv hv' hl hm).trans_le
    ((add_le_add_right (div_le_div_of_nonneg_left (div_pos h.left.rp C.bp).le
      (hg.slope_pos hv hv') (h.slope_le hv hv')) _).trans_eq
        (ratio (C.cap hb hb' hh hh') hg hv hv' hl hr).symm)

end Chart

end
end SPR.N9.RatioCost
