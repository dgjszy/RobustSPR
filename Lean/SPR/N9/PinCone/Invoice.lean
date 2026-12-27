import SPR.N9.PinCone.Upper
import SPR.N9.PinCone.Layout
import SPR.N9.TailQuad.Extract

/-!
# Eliminating the last Newton coefficient between a trial point and j

The V block vanishes at j. This turns the two-pair extrapolation into
a bound on the upper triple with its actual quadratic residual.
-/
namespace SPR.N9.PinCone
open Shift Polynomial Set
noncomputable section
variable {D : Data} {M J : ℝ[X]} {w v p q : ℝ}

theorem trial (h : D.Valid) (hw : Pair (D.Q false false) M w v)
    (hp : Pair (D.Q false true) J p q) (hwv : w < v) (hpq : p < q)
    (hsw : D.w 4 < w) (hvh : v < D.w 6) (hjp : D.w 7 < p) (hql : q < D.w 8)
    {t : ℝ} (ht : t ∈ Ioo v p) :
    let j := D.w 7
    (D.Q true true).eval j * third w v t <
      square p q j * (price D true * square w v j * third w v t +
        (D.w 6 - v) * third w v j * reading D p q t) := by
  obtain ⟨e,_,u,y⟩ := upper h hw hp hwv hpq hsw hvh hjp hql
  have pos {z : ℝ} (hz : v < z) : 0 < third w v z :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr (hwv.trans hz))) (sub_pos.mpr hz)
  have h₁ := mul_lt_mul_of_pos_right y (pos ht.1)
  have h₂ := mul_lt_mul_of_pos_left (u t ht)
    (mul_pos (sub_pos.mpr hvh) (pos (hvh.trans (h.mono 6 7 (by decide) (by decide) (by decide)))))
  have ej : (D.Q true true).eval (D.w 7) = (D.Q false true).eval (D.w 7) := by
    simp only [Data.Q,eval_add,eval_mul,h.weak false 7 (by decide) (by decide) (by decide),zero_mul]
  dsimp only
  rw [ej,hp.read,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (regular hpq hjp)
  linear_combination h₁ + h₂

end
end SPR.N9.PinCone

namespace SPR.N9.FreePin.Layout.Tail
open Polynomial Shift PinCone Set
noncomputable section
variable {M : Layout} {L : ℝ[X]}

/-- Use the contacts of all four corners without changing the width. -/
theorem trial_price (H : M.Tail L) {t : ℝ} (ht : t ∈ Ioo M.fourH.t M.seven.t) :
    let w := M.four.t
    let v := M.fourH.t
    let p := M.seven.t
    let q := M.sevenH.t
    let j := M.D.w 7
    ((j - M.low.t) * (j - M.high.t) * (j - M.six.t)) ^ 2 * L.eval j * third w v t <
      square p q j * (L.coeff 2 * square w v j * third w v t +
        (M.D.w 6 - v) * third w v j * reading M.D p q t) := by
  obtain ⟨J,K,h⟩ := M.crossing
  have hh := PinCone.trial M.ok h.early h.late M.order_uv M.order_pq
    (M.four.left 4 (by decide) (by decide))
    (M.fourH.right 6 (by decide) (by decide))
    (M.seven.left 7 (by decide) (by decide))
    (M.sevenH.right 8 (by decide) (by decide)) ht
  dsimp only
  rw [← H.reconstruction,H.top]
  exact hh

end
end SPR.N9.FreePin.Layout.Tail
