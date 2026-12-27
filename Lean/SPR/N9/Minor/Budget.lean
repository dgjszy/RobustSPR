import SPR.N9.Minor.Mixture

/-!
# A single cost for the two evaluations of the width
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def factor := edge L.x L.y L.e * (1 + L.e * L.z)

theorem edge_pos : 0 < edge L.x L.y L.e := by
  have he := L.ep
  have hx := L.xp
  have hy := L.yp
  simp only [edge,N,Nat.cast_one]
  positivity

theorem factor_pos : 0 < L.factor :=
  mul_pos L.edge_pos (add_pos zero_lt_one (mul_pos L.ep L.zp))

theorem factor_eq : L.factor = 1 + L.e * rate L.x L.y L.z L.e := by
  simp only [factor,edge,rate,N,Nat.cast_one]
  ring

theorem power (i : ℕ) : L.e * sumPow L.F i = L.F ^ i - 1 := by
  induction i with
  | zero => simp [sumPow,N]
  | succ i ih =>
    rw [sumPow,mul_add,ih,pow_succ]
    change _ = L.F ^ i * (1 + L.e) - 1
    ring

theorem cost (a : ℕ → ℝ) :
    L.e * L.K a = L.factor * poly a L.F - sum₅ a := by
  rw [L.factor_eq,K,poly,sum₅,mul_sum,mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [price,N,Nat.cast_one]
  change L.e * (a i * (sumPow L.F i + rate L.x L.y L.z L.e * L.F ^ i)) = _
  linear_combination a i * L.power i
end Site

end
end SPR.N9.Minor

