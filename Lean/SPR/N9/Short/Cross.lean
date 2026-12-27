import SPR.N9.Short.Read

/-!
# Read at the two common weak odd zeros
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable {m : ℕ} (L : Layout m)

abbrev R := L.D.Q true false
abbrev X₀ := L.D.P false

theorem cross (e : Bool) {t : ℝ} (ht : (L.D.P true).eval t = 0) :
    (L.D.Q true e).eval t = L.X₀.eval t * L.F.eval t := by
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,ht,mul_zero,zero_mul,add_zero]

theorem cc : (L.D.P true).eval L.c = 0 := L.valid.weak true 2 (by decide) (by decide) (by decide)
theorem dd : (L.D.P true).eval L.d = 0 := L.valid.weak true 4 (by decide) (by decide) (by decide)

theorem Xc : L.X₀.eval L.c < 0 := by
  have h₁ := L.cu.trans (L.uv.trans L.vs)
  have h₂ := L.cd.trans L.dh
  rw [X₀,L.valid.weak_eval]
  change (L.D.P false).coeff 4 *
    ((L.c-L.r)*(L.c-L.s)*(L.c-L.h)*(L.c-L.l)) < 0
  rw [mul_assoc _ (L.c-L.h)]
  exact mul_neg_of_pos_of_neg (L.valid.lead) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr L.rc) (sub_neg.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr L.cl)))

theorem Xd : 0 < L.X₀.eval L.d := by
  rw [X₀,L.valid.weak_eval]
  change 0 < (L.D.P false).coeff 4 *
    ((L.d-L.r)*(L.d-L.s)*(L.d-L.h)*(L.d-L.l))
  rw [mul_assoc _ (L.d-L.h)]
  exact mul_pos (L.valid.lead) (mul_pos
    (mul_pos (sub_pos.mpr (L.rc.trans L.cd)) (sub_pos.mpr L.sd))
    (mul_pos_of_neg_of_neg (sub_neg.mpr L.dh) (sub_neg.mpr L.dl)))

theorem Fc : L.F.eval L.c < 0 :=
  L.valid.second false true L.αc (L.cu.trans (L.ui.trans L.iβ))

theorem Fd : 0 < L.F.eval L.d :=
  L.valid.third false true (L.βv.trans L.vd) L.dγ

theorem pos_c (e : Bool) : 0 < (L.D.Q true e).eval L.c :=
  (L.cross e L.cc).trans_gt (mul_pos_of_neg_of_neg L.Xc L.Fc)

theorem pos_d (e : Bool) : 0 < (L.D.Q true e).eval L.d :=
  (L.cross e L.dd).trans_gt (mul_pos L.Xd L.Fd)

theorem joint (e : Bool) :
    growth L.c L.d (L.D.Q true e) =
      step L.c L.d L.r + step L.c L.d L.s + step L.c L.d L.h + step L.c L.d L.l +
      (step L.c L.d L.α + step L.c L.d L.β + step L.c L.d L.γ + step L.c L.d L.ζ) := by
  have he : growth L.c L.d (L.D.Q true e) = growth L.c L.d L.X₀ + growth L.c L.d L.F := by
    rw [growth,L.cross e L.cc,L.cross e L.dd]
    exact change_mul L.Xc.ne L.Xd.ne' L.Fc.ne L.Fd.ne'
  rw [he,X₀,F,factor_growth (L.valid.w_order).injective (L.valid.hi)
    (L.valid.w_zero) L.Xc.ne L.Xd.ne',
    factor_growth (L.valid.z_order false true).injective (L.valid.edge false true)
      (L.valid.root false true) L.Fc.ne L.Fd.ne',Fin.sum_univ_four,Fin.sum_univ_four]
  rfl

theorem at_c :
    L.Q.eval L.c =
      L.A*(L.c-L.r)*(L.γ-L.c)*(L.l-L.c)*(L.c-L.α)*(L.h-L.c)*(L.ζ-L.c)*
        (L.β-L.c)*(L.s-L.c) := by
  have he : (L.D.P true).eval L.c = 0 :=
    L.valid.weak true 2 (by decide) (by decide) (by decide)
  rw [Q,Data.Q,eval_add,eval_mul,eval_mul,eval_mul,he,mul_zero,zero_mul,add_zero,
    L.valid.weak_eval,L.valid.edge_eval]
  change (L.D.P false).coeff 4 * ((L.c-L.r)*(L.c-L.s)*(L.c-L.h)*(L.c-L.l)) *
    (L.F.coeff 4 * ((L.c-L.α)*(L.c-L.β)*(L.c-L.γ)*(L.c-L.ζ))) = _
  unfold A
  rw [← neg_sub L.s L.c,← neg_sub L.h L.c,← neg_sub L.l L.c,← neg_sub L.β L.c,
    ← neg_sub L.γ L.c,← neg_sub L.ζ L.c]
  ring

theorem neg : (L.D.P true).coeff 3 < 0 := by
  have hp : 0 < (L.D.P true).eval L.a := L.low.sign true
  rw [L.valid.cubic,eval_mul,eval_C,eval_mul,eval_mul,eval_sub,eval_sub,eval_sub,eval_X,
    eval_C,eval_C,eval_C] at hp
  exact neg_of_mul_pos_left hp
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr L.ac)
      (sub_neg.mpr (L.ac.trans L.cd))) (sub_neg.mpr (L.ac.trans L.cj))).le

theorem W_degree : L.W.natDegree ≤ 4 :=
  (natDegree_sub_le _ _).trans (max_le (L.valid.edge true true) (L.valid.edge true false))

theorem R_eq : L.Q - X * L.D.P true * L.W = L.R := by
  unfold R Q W Data.Q Data.W
  ring

theorem whole : 0 < L.Q.eval 0 := by
  simp only [Q,Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
  exact mul_pos L.valid.start (L.valid.initial false true)

theorem high_eq (v : Bool) :
    (L.D.Q true v).coeff 8 = L.A + (L.D.P true).coeff 3 * (L.D.A true v).coeff 4 := by
  have h₁ : (X * L.D.P true).natDegree ≤ 4 :=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le L.valid.lo)
  rw [Data.Q,coeff_add,show 8 = 4+4 by rfl,
    coeff_mul_add_eq_of_natDegree_le L.valid.hi (L.valid.edge false true),
    coeff_mul_add_eq_of_natDegree_le h₁ (L.valid.edge true v),show 4 = 3+1 by rfl,
    coeff_X_mul]

end
end SPR.N9.Short.Layout

