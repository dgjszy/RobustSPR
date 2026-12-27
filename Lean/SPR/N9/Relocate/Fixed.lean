import SPR.N9.Relocate.Order

/-!
# The thirteen unaffected signs and the two directions of motion
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem hold {t g : ℝ} {s : Bool} (h : Signed s (C.base.eval t))
    (he : C.strip.eval t = 0 ∨ t = C.v ∨ t = C.y ∨ (C.sheet false true).eval t = 0) :
    Signed s ((C.probe g).eval t) := by
  rw [C.read]
  rcases he with he|he|he|he <;> simp only [he,sub_self,zero_mul,mul_zero,sub_zero] at * <;>
    exact h

theorem earlier {t g : ℝ} (ht : 0 < t) (hv : t < C.v) (hp : 0 < g)
    (hs : 0 < C.strip.eval t) (he : C.base.eval t < 0) : (C.probe g).eval t < 0 := by
  rw [C.read]
  exact sub_neg.mpr (he.trans_le (mul_nonneg ((mul_pos (mul_pos hs hp)
    (mul_pos_of_neg_of_neg (sub_neg.mpr hv) (sub_neg.mpr (hv.trans C.vy)))).le)
    (C.nonneg t ht)))

theorem later {t g : ℝ} (hy : C.y < t) (hp : 0 < g) (he : C.base.eval t < 0) :
    (C.probe g).eval t < 0 := by
  have ht := C.zpos.trans (C.zη.trans (C.ηv.trans (C.vy.trans hy)))
  rw [C.read]
  exact sub_neg.mpr (he.trans_le (mul_nonneg (mul_pos (mul_pos
    (C.far t (C.ny.trans hy)) hp)
    (mul_pos (sub_pos.mpr (C.vy.trans hy)) (sub_pos.mpr hy))).le (C.nonneg t ht)))

theorem raiseK {g : ℝ} (hp : 0 < g) : 0 < (C.probe g).eval C.K := by
  have ht := C.zpos.trans (C.zη.trans (C.ηi.trans C.iK))
  have hn := C.minus C.K C.iK (C.Kv.trans (C.vd.trans (C.dx.trans C.xk)))
  rw [C.read]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hp)
      (mul_pos_of_neg_of_neg (sub_neg.mpr C.Kv) (sub_neg.mpr (C.Kv.trans C.vy)))).le
    (C.nonneg _ ht)) C.signK)

end Layout

end
end SPR.N9.Relocate
