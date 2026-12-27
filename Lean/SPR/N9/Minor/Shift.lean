import SPR.N9.Minor.Order
import SPR.N9.Origin.Translate

/-!
# All five coefficients of the translated ordinary width
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

open SPR.N8.Middle (Width)

def a (i : ℕ) := (taylor L.b L.W).coeff i

theorem odd : Width L.W :=
  ⟨(natDegree_sub_le ..).trans (max_le (L.ok.edge true true) (L.ok.edge true false)),
    L.ok.widths true,L.ok.pos true⟩

theorem even : Width L.E :=
  ⟨(natDegree_sub_le ..).trans (max_le (L.ok.edge false true) (L.ok.edge false false)),
    L.ok.widths false,L.ok.pos false⟩

theorem an (i : ℕ) : 0 ≤ L.a i := (Origin.moved_width L.bp L.odd).coeff i

theorem shift (t : ℝ) : Site.poly L.a t = L.W.eval (L.b + t) := by
  have hd := (Origin.moved_width L.bp L.odd).degree
  rw [add_comm,← taylor_eval,eval_eq_sum_range' (show (taylor L.b L.W).natDegree < 5 by omega)]
  rfl

theorem a₂eq : L.a 2 = L.W.coeff 2 + 3 * L.b * L.W.coeff 3 + 6 * L.b ^ 2 * L.W.coeff 4 := by
  have hd := L.odd.degree
  have hh := natDegree_hasseDeriv_le L.W 2
  rw [a,taylor_coeff,eval_eq_sum_range' (show (hasseDeriv 2 L.W).natDegree < 3 by omega)]
  norm_num [Finset.sum_range_succ,hasseDeriv_coeff,Nat.choose]
  ring

theorem a₃eq : L.a 3 = L.W.coeff 3 + 4 * L.b * L.W.coeff 4 := by
  have hd := L.odd.degree
  have hh := natDegree_hasseDeriv_le L.W 3
  rw [a,taylor_coeff,eval_eq_sum_range' (show (hasseDeriv 3 L.W).natDegree < 2 by omega)]
  norm_num [Finset.sum_range_succ,hasseDeriv_coeff,Nat.choose]
  ring

theorem a₄eq : L.a 4 = L.W.coeff 4 := Origin.moved_top L.odd.degree L.b

theorem paid₃ : 3 * L.b * L.a 3 ≤ 2 * L.a 2 := by
  rw [L.a₂eq,L.a₃eq]
  linarith only [L.odd.coeff 2,mul_nonneg L.bp.le (L.odd.coeff 3)]

theorem paid₄ : 4 * L.b * L.a 4 ≤ L.a 3 := by
  rw [L.a₃eq,L.a₄eq]
  linarith only [L.odd.coeff 3]

theorem sum_eq : Site.sum₅ L.a = L.W.eval L.v := by
  simpa only [Site.poly,one_pow,mul_one,←L.bv,Site.sum₅] using L.shift 1

end Frame

end
end SPR.N9.Minor

