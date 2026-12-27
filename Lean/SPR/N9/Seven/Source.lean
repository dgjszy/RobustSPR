import SPR.N9.Seven.Sheets
import SPR.N9.Seven.Exclude

/-!
# The original seven pins supply the entire contradiction
-/

namespace SPR.N9.Seven

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame

variable (L : Frame)

variable {g : ℝ} (h : L.Pole g)

def source : (L.stage h).Source := by
  refine ⟨fun t => L.E.eval t / L.F₁.coeff 4,fun t => L.gain * L.V.eval t,
    L.gain * L.V.derivative.eval L.w,(L.V.hasDerivAt L.w).const_mul _,
    mul_nonneg L.gp.le L.rising,?_,?_,?_,L.identity h,?_,?_,?_,?_,?_⟩
  · exact L.E.differentiable.div_const _
  · intro x y hx hy
    exact div_le_div_of_nonneg_right (L.ok.width_mono false hx hy) L.fee_pos.le
  · intro x y hx hy
    exact mul_le_mul_of_nonneg_left (L.ok.width_mono true hx hy) L.gp.le
  · intro t ht
    have he := (L.ok.sheet false true).nonneg t ht.le
    rw [L.q01 h] at he
    exact nonneg_of_mul_nonneg_right he L.sp
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((L.q10 h L.a).symm.trans
      (L.low.zero true false (by decide) (by decide)))).resolve_left L.sp.ne'
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((L.q10 h L.b).symm.trans
      (L.high.zero true false (by decide) (by decide)))).resolve_left L.sp.ne'
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((L.q11 h L.w).symm.trans
      (L.middle.zero true true (by decide) (by decide)))).resolve_left L.sp.ne'
  · intro t ht
    have he := (L.ok.sheet true true).nonneg t ht.le
    rw [L.q11 h] at he
    exact nonneg_of_mul_nonneg_right he L.sp

include L in
theorem exclude : False := by
  obtain ⟨g,hg⟩ := L.saturated
  exact (L.stage hg).exclude (L.source hg)

end Frame

end
end SPR.N9.Seven

