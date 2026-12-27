import SPR.N9.Span.Quartic

/-!
# The two common readings and the sign of the weak cubic
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

theorem cross (e : Bool) {t : ℝ} (ht : (L.D.P false).eval t = 0) :
    (L.D.Q e true).eval t = L.X₀.eval t * L.F.eval t := by
  rw [Data.Q,eval_add,eval_mul,eval_mul,ht,zero_mul,zero_add]

theorem cc : (L.D.P false).eval L.c = 0 := L.valid.weak false 3 (by decide) (by decide) (by decide)
theorem dd : (L.D.P false).eval L.d = 0 := L.valid.weak false 5 (by decide) (by decide) (by decide)

theorem Xc : L.X₀.eval L.c < 0 := by
  have h₁ := L.cu.trans (L.uv.trans L.vs)
  have h₂ := L.cd.trans L.dh
  rw [X₀,L.valid.hi_eval]
  change (L.D.P true).coeff 4 *
    ((L.c-L.r)*(L.c-L.s)*(L.c-L.h)*(L.c-L.l)) < 0
  rw [mul_assoc _ (L.c-L.h)]
  exact mul_neg_of_pos_of_neg (L.valid.lead) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr L.rc) (sub_neg.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr L.cl)))

theorem Xd : 0 < L.X₀.eval L.d := by
  rw [X₀,L.valid.hi_eval]
  change 0 < (L.D.P true).coeff 4 *
    ((L.d-L.r)*(L.d-L.s)*(L.d-L.h)*(L.d-L.l))
  rw [mul_assoc _ (L.d-L.h)]
  exact mul_pos (L.valid.lead) (mul_pos
    (mul_pos (sub_pos.mpr (L.rc.trans L.cd)) (sub_pos.mpr L.sd))
    (mul_pos_of_neg_of_neg (sub_neg.mpr L.dh) (sub_neg.mpr L.dl)))

theorem Fc : L.F.eval L.c < 0 :=
  L.valid.second true true L.αc (L.cu.trans (L.ui.trans L.iβ))

theorem Fd : 0 < L.F.eval L.d :=
  L.valid.third true true (L.βv.trans L.vd) L.dγ

theorem pos_c (e : Bool) : 0 < (L.D.Q e true).eval L.c :=
  (L.cross e L.cc).trans_gt (mul_pos_of_neg_of_neg L.Xc L.Fc)

theorem pos_d (e : Bool) : 0 < (L.D.Q e true).eval L.d :=
  (L.cross e L.dd).trans_gt (mul_pos L.Xd L.Fd)

theorem joint (e : Bool) :
    growth L.c L.d (L.D.Q e true) =
      step L.c L.d L.r + step L.c L.d L.s + step L.c L.d L.h + step L.c L.d L.l +
      (step L.c L.d L.α + step L.c L.d L.β + step L.c L.d L.γ + step L.c L.d L.ζ) := by
  have he : growth L.c L.d (L.D.Q e true) = growth L.c L.d L.X₀ + growth L.c L.d L.F := by
    rw [growth,L.cross e L.cc,L.cross e L.dd]
    exact change_mul L.Xc.ne L.Xd.ne' L.Fc.ne L.Fd.ne'
  rw [he,X₀,F,factor_growth (L.valid.hi_order).injective (L.valid.hi)
    (L.valid.hi_roots) L.Xc.ne L.Xd.ne',
    factor_growth (show StrictMono (L.D.z true true) from
      fun _ _ ↦ L.valid.upper true true).injective (L.valid.deg true true)
      (L.valid.root true true) L.Fc.ne L.Fd.ne',Fin.sum_univ_four,Fin.sum_univ_four]
  rfl


theorem cubic_pos : 0 < (L.D.P false).coeff 3 := by
  have hp : (L.D.P false).eval L.a < 0 := L.low.sign false
  rw [L.valid.lo_factor,eval_mul,eval_C,eval_mul,eval_mul,eval_sub,eval_sub,eval_sub,eval_X,
    eval_C,eval_C,eval_C] at hp
  exact pos_of_mul_neg_left hp
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr L.ac)
      (sub_neg.mpr (L.ac.trans L.cd))) (sub_neg.mpr (L.ac.trans L.cj))).le

theorem W_degree : L.W.natDegree ≤ 4 :=
  (natDegree_sub_le _ _).trans (max_le (L.valid.deg false true) (L.valid.deg false false))

theorem R_eq : L.Q - C (-1) * L.D.P false * L.W = L.R := by
  unfold R Q W Data.Q Data.W
  rw [map_neg,map_one]
  ring

end
end SPR.N9.Span.Layout

