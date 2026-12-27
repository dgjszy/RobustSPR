import SPR.N9.Pair55.Chord
import SPR.N9.Ratio.Bounds

/-!
# The two actual spectra agree at both weak odd roots
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout 5)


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
  exact mul_neg_of_pos_of_neg (L.valid.lead _) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr L.rc) (sub_neg.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr L.cl)))

theorem Xd : 0 < L.X₀.eval L.d := by
  rw [X₀,L.valid.weak_eval]
  change 0 < (L.D.P false).coeff 4 *
    ((L.d-L.r)*(L.d-L.s)*(L.d-L.h)*(L.d-L.l))
  rw [mul_assoc _ (L.d-L.h)]
  exact mul_pos (L.valid.lead _) (mul_pos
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
  rw [he,X₀,F,factor_growth (L.valid.w_order false).injective (L.valid.deg false)
    (L.valid.w_zero false) L.Xc.ne L.Xd.ne',
    factor_growth (L.valid.z_order false true).injective (L.valid.edge false true)
      (L.valid.root false true) L.Fc.ne L.Fd.ne',Fin.sum_univ_four,Fin.sum_univ_four]
  rfl

theorem floor_four :
    2 * (step L.c L.d L.a + step L.c L.d L.b + step L.c L.d L.x + step L.c L.d L.y) ≤
      growth L.c L.d L.R := by
  have hr := quartet L.ab (L.bc.trans (L.cd.trans (L.dh.trans L.hx))) (L.xγ.trans L.γy)
  have hp (i : Fin 4) : 0 < ![L.a,L.b,L.x,L.y] i :=
    L.low.pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.R.eval (![L.a,L.b,L.x,L.y] i) = 0 := by
    fin_cases i
    · exact L.low.zero true false (by decide) (by decide)
    · exact L.high.zero true false (by decide) (by decide)
    · exact L.late.zero true false (by decide) (by decide)
    exact L.last.zero true false (by decide) (by decide)
  have hf := (saturated (L.valid.sheet true false) hr.injective hp hz
    (L.rp.trans L.rc) L.cd (L.pos_c false) (L.pos_d false)).1
  rw [Fin.sum_univ_four] at hf
  exact hf


end
end SPR.N9.Crown.Layout


