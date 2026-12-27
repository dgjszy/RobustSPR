import SPR.N9.Arc.Read
import SPR.N9.Arc.Width

/-!
# The two backward readings come from one double zero
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

open Tangent SPR.General.RadiusBound

variable {L} {q : ℝ[X]} {u v R : ℝ} (h : L.Line q)

include h in
theorem Line.square (hu : L.τ < v) (hv : v < L.x)
    (hR : Reading v u q (1 - R) (-R)) :
    Reading v u L.S (((1 - left u v L.τ) * (1 + right u v L.x) *
      (1 + right u v L.y) * (1 + right u v L.w)) ^ 2 * (1 - R))
      (2 * (-left u v L.τ + right u v L.x + right u v L.y + right u v L.w) - R) := by
  have hg := (((((before (u := u) hu).mul (after hv)).mul (after (hv.trans L.xy))).mul
    (after (hv.trans (L.xy.trans L.yw)))).sq).mul hR
  rw [h.factor,pts,nodeProduct,Fin.prod_univ_four,sub_eq_add_neg _ R]
  simp only [sub_eq_add_neg,Matrix.cons_val_zero,Matrix.cons_val_one] at hg ⊢
  exact hg

theorem odd_factor (D : Layout) :
    -(D.T * D.W) = -(C ((D.D.P true).coeff 4) * X * (X - C D.c) *
      (X - C D.j) * (X - C D.z) * ((X - C D.d) * D.W)) := by
  have he := Shift.factor (D.valid.w_order true).injective (D.valid.deg true)
    (D.valid.w_zero true)
  rw [nodeProduct,Fin.prod_univ_four] at he
  unfold T
  conv_lhs => rw [he]
  change -(X * (C ((D.D.P true).coeff 4) * ((X-C D.c)*(X-C D.d)*(X-C D.j)*(X-C D.z))) *
    D.W) = _
  ring

theorem odd_read (D : Layout) (hu : 0 < u) (hv : u < v) (hc : D.c < v)
    (hd : v < D.d) (hj : v < D.j) (hk : D.d < u + v) (hw : D.W.natDegree ≤ 3) :
    ∃ V s, V ≤ 1 + s ∧ Reading v u (-(D.T * D.W))
      ((1 - left u v 0) * (1 - left u v D.c) * (1 + right u v D.j) *
        (1 + right u v D.z) * V)
      (-left u v 0 - left u v D.c + right u v D.j + right u v D.z + s) := by
  have hp := hu.trans hv
  have he := D.valid.pos true _ hp
  let P := (X - C D.d)*D.W
  have hn : P.eval v ≠ 0 := by
    unfold P
    rw [eval_mul,eval_sub,eval_X,eval_C]
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hd) he).ne
  have hh : Reading v u P (P.eval u / P.eval v) ((u-v)*P.derivative.eval v / P.eval v) :=
    ⟨hn,(div_mul_cancel₀ _ hn).symm,(div_mul_cancel₀ _ hn).symm⟩
  have hb := backward hw (D.valid.widths true) hu hv hk hd he hh
  refine ⟨_,_,hb,?_⟩
  have ha := Reading.constant (p := C ((D.D.P true).coeff 4)) (x := v) (y := u)
    (by rw [eval_C]; exact (D.valid.lead true).ne') (by simp)
  have h₁ := (((((ha.mul (at_X hp)).mul (before hc)).mul (after hj)).mul
    (after (hj.trans D.jz))).mul hh).neg
  rw [odd_factor,sub_eq_add_neg (-left u v 0)]
  simpa only [one_mul,zero_add] using h₁

end Layout

end
end SPR.N9.Arc

