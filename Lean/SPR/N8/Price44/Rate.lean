import SPR.N8.Price44.Assoc
import SPR.N8.Price44.Mixed

/-!
# Two successive refinements of the upper bound on the third contact distance
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

theorem ah {u : Fr} (hu : Hi u A.w) : Hi (alpha c u) A.alpha := by
  have hy := l1.sub (jh C) A.j1.le
  have hz := fall hy (jh C) hu (add_pos A.jp (mul_pos A.wp A.y))
  have hr := ((il C).sub hu A.wi.le).mul hz
  unfold alpha
  rw [assoc (i c-u)]
  have ht := C.alpha
  unfold Model.alpha at ht ⊢
  rw [mul_div_assoc] at ht ⊢
  exact h1.sub hr (by linarith only [ht])

theorem rateH {u : Fr} (hu : Hi u A.w) : Hi (rate c u) A.V := by
  have hs := (l1.sub (roomH C) A.h1.le).mul (rhoL C)
  have hp := mul_pos (sub_pos.mpr A.h1) (zero_lt_one.trans A.rm)
  have ht := rise (roomH C) hs (il C) (add_pos hp (mul_pos A.ip A.hp))
  apply (h2.weaken A.vp.le A.v2).best
  rw [assoc]
  have he := C.rate
  rw [mul_div_assoc] at he
  exact ((ah C hu).mul ht).weaken A.vp.le he

theorem nextH {u : Fr} (hu : Hi u A.w) : Hi (twice c u) A.w := by
  apply ((bh C).weaken A.wp.le A.wb.le).best
  have hx := cap ((bh C).mul (rateH C hu))
  rwa [← (eq_div_iff (add_pos zero_lt_one (mul_pos A.bp A.vp)).ne').mpr A.we] at hx

theorem w1H : Hi (w₁ c) A.w := nextH C ((bh C).weaken A.wp.le A.wb.le)
theorem wH : Hi (w c) A.w := nextH C (w1H C)
theorem eH : Hi (e c) A.V := rateH C (w1H C)

theorem fH : Hi (F c) A.F :=
  ((h1.div (l1.sub (bh C) A.b1.le) (sub_pos.mpr A.b1)).weaken A.fp.le A.F1).best
    (((roomH C).mul (h1.add ((ah C (w1H C)).div (rhoL C)
      (zero_lt_one.trans A.rm)))).weaken A.fp.le C.slope)

end Test

end
end SPR.N8.Price44
