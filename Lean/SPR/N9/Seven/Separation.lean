import SPR.N9.Seven.Price
import SPR.N9.Seven.Form
import SPR.N9.Ratio.Bounds

/-!
# The weak chord separates strictly in the nonic case
-/

namespace SPR.N9.Seven

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame

variable (L : Frame)

theorem weak_gain : growth L.a L.b L.P + growth L.a L.b L.E = growth L.a L.b L.Q := by
  rw [← growth_mul (L.low.sign false).ne (L.high.sign false).ne
    (L.ok.pos false _ L.low.pos).ne' (L.ok.pos false _ L.high.pos).ne']
  have he : L.Q = L.D.Q true false - L.P * L.E := by
    unfold Q Data.Q P E Data.W
    ring
  unfold growth
  rw [he,eval_sub,eval_sub,L.low.zero true false (by decide) (by decide),
    L.high.zero true false (by decide) (by decide),zero_sub,zero_sub,change_neg]

theorem spectrum_step :
    2 * (step L.a L.b L.τ + step L.a L.b L.x + step L.a L.b L.y + step L.a L.b L.p) ≤
      growth L.a L.b L.Q := by
  have he : L.Q = L.D.Q true false - L.P * L.E := by
    unfold Q Data.Q P E Data.W
    ring
  have hh (m : Pin L.D 1 false) : 0 < L.Q.eval m.t := by
    rw [he,eval_sub,m.zero true false (by decide) (by decide),zero_sub,eval_mul]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (m.sign false) (L.ok.pos _ _ m.pos))
  have ht : 0 < L.Q.eval L.b := by
    rw [he,eval_sub,L.high.zero true false (by decide) (by decide),zero_sub,eval_mul]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (L.high.sign false) (L.ok.pos _ _ L.high.pos))
  have hr := quartet (L.τa.trans (L.ab.trans L.bx)) L.xy L.yp
  have hp (i : Fin 4) : 0 < ![L.τ,L.x,L.y,L.p] i :=
    L.first.pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.Q.eval (![L.τ,L.x,L.y,L.p] i) = 0 := by
    obtain ⟨hτ,hx,hy,hl⟩ := L.zeroes
    fin_cases i
    · exact hτ
    · exact hx
    · exact hy
    exact hl
  have h := (Ratio.saturated (L.ok.sheet false false) hr.injective hp hz L.low.pos L.ab
    (hh L.low) ht).1
  rw [Fin.sum_univ_four] at h
  exact h

theorem prefix_growth : 0 < step L.a L.b L.r + step L.a L.b L.s := by
  have hu : growth L.a L.b L.P =
      step L.a L.b L.r + step L.a L.b L.s + step L.a L.b L.h + step L.a L.b L.l :=
    L.low.weak_growth L.high L.ok false
  have hi := step_left L.ab L.layout.first L.τa
  have hj := step_right L.ab L.layout.bi L.layout.ix
  have hk := step_right L.ab (L.bx.trans L.layout.xk) L.layout.kz
  have hn := step_right L.ab L.layout.bn (L.nz.trans L.zp)
  have hm : 0 ≤ growth L.a L.b L.E := change_nonneg (L.ok.pos false _ L.low.pos)
    (L.ok.width_mono _ L.low.pos L.ab.le)
  have hw := step_neg L.ab (L.bx.trans L.layout.xh)
  have hl := step_neg L.ab ((L.bx.trans L.xy).trans L.layout.zl)
  change step L.a L.b L.α < step L.a L.b L.τ at hi
  change step L.a L.b L.i < step L.a L.b L.x at hj
  change step L.a L.b L.k < step L.a L.b L.y at hk
  change step L.a L.b L.n < step L.a L.b L.p at hn
  change step L.a L.b L.h < 0 at hw
  change step L.a L.b L.l < 0 at hl
  linarith only [L.spectrum_step,L.lower_growth,L.edge,L.weak_gain,hu,hi,hj,hk,hn,hm,hw,hl]

end Frame

end
end SPR.N9.Seven

