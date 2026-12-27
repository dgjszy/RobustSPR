import SPR.N8.Five.Radius

/-!
# The last two coordinates compared with the terminal cells
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem brackets : B.j < R.k ∧ B.l < R.n := by
  have hh := P.last
  rw [R.eq] at hh
  have hf := R.fv.trans B.vl
  have hg := R.gv.trans B.vl
  have hl := mul_pos (sub_pos.mpr hf) (sub_pos.mpr hg)
  have hn : B.l < R.n := by
    by_contra! h
    exact hh.not_ge (mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr (R.kn.le.trans h)))
      (sub_nonneg.mpr h))
  refine ⟨?_,hn⟩
  have hj := P.third
  rw [R.eq] at hj
  have ht := mul_pos (sub_pos.mpr (R.fv.trans B.vj)) (sub_pos.mpr (R.gv.trans B.vj))
  by_contra! h
  exact hj.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le (sub_nonneg.mpr h))
    (sub_neg.mpr (B.jl.trans hn)).le)

theorem length : B.l - B.v < R.Y := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr I.vo).le
  rw [R.yEq]
  have h := mul_lt_mul_of_pos_right (sub_lt_sub_right (brackets R).2 B.v) (sub_pos.mpr I.vo)
  exact h.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right R.ok _) (sub_pos.mpr R.vn).le
    |>.trans_eq (mul_comm _ _))

theorem length' (hm : B.m < B.j) :
    (B.m - B.v) * (B.l - B.v) < R.Y * (I.Ω - B.v) := by
  rw [R.yEq]
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right (hm.trans (brackets R).1) B.v)
    (sub_pos.mpr B.vl)).trans (mul_lt_mul_of_pos_left
      (sub_lt_sub_right (brackets R).2 B.v) (sub_pos.mpr R.vk))

end
end SPR.N8.Tail56
