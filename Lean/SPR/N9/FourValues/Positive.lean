import SPR.N9.FourValues.Interpolation
import SPR.N9.SixValues.Physical

/-!
# Positive interpolation weights in both reading directions

Only the strict interlacing of the seven weak roots and the original
positive leading coefficient are used.
-/
namespace SPR.N9.FourValues
noncomputable section
open Shift Polynomial SPR.General.RadiusBound

def roots (D : Data) : Fin 4 → ℝ := ![D.w 2,D.w 4,D.w 6,D.w 8]

variable {D : Data}

theorem weights (h : D.Valid) (hp : 0 < (D.P false).coeff 3) (i : Fin 4) :
    0 < weight (roots D) (D.P false) i := by
  have a := h.mono 2 3 (by decide) (by decide) (by decide)
  have b := h.mono 3 4 (by decide) (by decide) (by decide)
  have c := h.mono 4 5 (by decide) (by decide) (by decide)
  have d := h.mono 5 6 (by decide) (by decide) (by decide)
  have e := h.mono 6 7 (by decide) (by decide) (by decide)
  have f := h.mono 7 8 (by decide) (by decide) (by decide)
  have hv (t : ℝ) : (D.P false).eval t =
      (D.P false).coeff 3 * ((t-D.w 3)*(t-D.w 5)*(t-D.w 7)) := by
    conv => lhs; rw [h.lo_factor]
    simp only [eval_mul,eval_C,eval_sub,eval_X]
  rw [weight,hv,eval_nodeOmit]
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl
  · rw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1,2,3} by decide]
    rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.prod_singleton]
    apply div_pos_of_neg_of_neg
    · exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr a) (sub_neg.mpr (a.trans (b.trans c))))
        (sub_neg.mpr (a.trans (b.trans (c.trans (d.trans e))))))
    · have ab := a.trans b
      have ad := ab.trans (c.trans d)
      exact mul_neg_of_neg_of_pos (sub_neg.mpr ab)
        (mul_pos_of_neg_of_neg (sub_neg.mpr ad) (sub_neg.mpr (ad.trans (e.trans f))))
  · rw [show (Finset.univ : Finset (Fin 4)).erase 1 = {0,2,3} by decide]
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.prod_singleton]
    apply div_pos
    · exact mul_pos hp (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sub_pos.mpr b) (sub_neg.mpr c))
        (sub_neg.mpr (c.trans (d.trans e))))
    · exact mul_pos (sub_pos.mpr (a.trans b)) (mul_pos_of_neg_of_neg
        (sub_neg.mpr (c.trans d)) (sub_neg.mpr (c.trans (d.trans (e.trans f)))))
  · rw [show (Finset.univ : Finset (Fin 4)).erase 2 = {0,1,3} by decide]
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1,3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.prod_singleton]
    apply div_pos_of_neg_of_neg
    · exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg
        (mul_pos (sub_pos.mpr (b.trans (c.trans d))) (sub_pos.mpr d)) (sub_neg.mpr e))
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (a.trans (b.trans (c.trans d))))
        (mul_neg_of_pos_of_neg (sub_pos.mpr (c.trans d)) (sub_neg.mpr (e.trans f)))
  · rw [show (Finset.univ : Finset (Fin 4)).erase 3 = {0,1,2} by decide]
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1,2} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.prod_singleton]
    have df := d.trans (e.trans f)
    have bf := b.trans (c.trans df)
    exact div_pos (mul_pos hp (mul_pos (mul_pos (sub_pos.mpr bf)
      (sub_pos.mpr df)) (sub_pos.mpr f))) (mul_pos (sub_pos.mpr (a.trans bf))
      (mul_pos (sub_pos.mpr (c.trans df)) (sub_pos.mpr (e.trans f))))

end
end SPR.N9.FourValues
