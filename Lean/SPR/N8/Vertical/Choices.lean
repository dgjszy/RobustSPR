import SPR.N8.Vertical.LeftTest

/-!
# The adaptive locations and the fixed cell location
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test
open Horizontal (cap mix loc location)

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h

theorem adaptive_ok (i : Bool) : adaptive i b = false := by
  obtain ⟨lp,lt,_⟩ := location F.at' i
  have h₁ := h.loc_low i
  have h₂ := h.loc_high i
  have hh : Hi (if i then 9/2 else 4) (Horizontal.factor i) := by
    cases i
    · exact h4
    · exact h9.div l2 (by norm_num)
  have hj := h1.sub (h.el.mul h₁) ((mul_le_of_le_one_right F.ep.le lt.le).trans F.et.le)
  exact h.left_ok h₁ h₂ lt ((hh.mul h₂).mul (hj.pow 2)) (F.adaptive i)

theorem fixed_ok : fixed b = false := by
  have hd : 0 < (b 1).lo.d := h.pos 1 (by decide)
  let x := val (b 1).lo
  have hv := exact_val (b 1).lo hd
  have ht : x < 1 := (below h.el hd).trans_lt F.et
  have hg : 1 < 2-x := by linarith only [ht]
  have hp := zero_lt_one.trans hg
  have hl := one_div_pos.mpr hp
  have hu := (div_lt_one hp).mpr hg
  have h₁ := l1.div (h2.sub hv.1 (show x ≤ 2 by linarith only [ht])) hp
  have h₂ := h1.div (l2.sub hv.2 (show x ≤ 2 by linarith only [ht])) hp
  have h₃ := h1.sub (h₁.mul h.al) ((mul_le_of_le_one_left F.ap.le hu.le).trans F.at'.le)
  have h₄ := h1.sub (h₁.mul h.el) ((mul_le_of_le_one_left F.ep.le hu.le).trans F.et.le)
  have h₅ := (l1.sub h₂ hu.le).mul (l1.sub h.ah F.at'.le)
  have hh := ((h₃.pow 2).mul (h₄.pow 2)).div h₅
    (mul_pos (sub_pos.mpr hu) (sub_pos.mpr F.at'))
  apply h.left_ok h₁ h₂ hu hh
  apply F.left_test hl hu
  rw [div_mul_cancel₀ _ (mul_pos (sub_pos.mpr hu) (sub_pos.mpr F.at')).ne',mul_pow,
    mul_comm _ F.a,mul_comm _ F.η]

end Inside

end Test

end
end SPR.N8.Vertical
