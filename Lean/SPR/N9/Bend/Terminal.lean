import Mathlib.Tactic

/-!
# The normalized scalar obstruction in (1641)
-/

namespace SPR.N9.Bend

noncomputable section


/-- Cleared parameters after setting q = (U-h)/h. -/
structure Terminal where
  h : ℝ
  q : ℝ
  U : ℝ
  E : ℝ
  e : ℝ
  K : ℝ
  d : ℝ
  hp : 0 < h
  h1 : h < 1
  qp : 0 < q
  u1 : 1 < U
  ue : U < E
  ep : 0 < e
  kp : 0 < K
  dp : 0 < d
  unit : U = h * (1 + q)
  loss : E * (1 - e) = U
  rate : K * q ^ 2 = (1 + q) * (q - (1 - h))
  defD : d * K = (U + e) * e
  price : (U + e) * (E - 1 + (1 - h) ^ 2) < K * (E - 1 + (1 - h) ^ 2 - (1 - h) * h * (E - 1))
  chord : h / (E - h) + h / (U - h) - h / (U - h + d) < 1
  limit : h * e < (1 - h) * U

namespace Terminal
variable (P : Terminal)

def r := 1 - P.h
def base := P.E - 1 + P.r ^ 2

theorem rp : 0 < P.r := sub_pos.mpr P.h1
theorem up : 0 < P.U := one_pos.trans P.u1
theorem E1 : 1 < P.E := P.u1.trans P.ue
theorem Ep : 0 < P.E := P.up.trans P.ue
theorem hu : P.h < P.U := P.h1.trans P.u1
theorem he : P.h < P.E := P.hu.trans P.ue
theorem bp : 0 < P.base := add_pos_of_pos_of_nonneg (sub_pos.mpr P.E1) (sq_nonneg _)

theorem budget : (P.U + P.e) * P.base < P.K * (P.base - P.r * P.h * (P.E - 1)) := P.price

theorem large : P.U + P.e < P.K := by
  apply lt_of_mul_lt_mul_right _ P.bp.le
  exact P.budget.trans (mul_lt_mul_of_pos_left
    (sub_lt_self _ (mul_pos (mul_pos P.rp P.hp) (sub_pos.mpr P.E1))) P.kp)

theorem diff : (P.K - P.U) * P.q ^ 2 = (P.h * P.q - P.r) * (1 - P.q ^ 2) := by
  unfold r
  rw [P.unit,sub_mul,P.rate]
  ring

theorem q1 : P.q < 1 := by
  have h₁ : P.U < P.K := by linarith only [P.large,P.ep]
  have h₂ : 0 < P.h * P.q - P.r := by unfold r; linarith only [P.unit,P.u1]
  have h₃ := mul_pos (sub_pos.mpr h₁) (pow_pos P.qp 2)
  rw [P.diff] at h₃
  have h₄ := pos_of_mul_pos_right h₃ h₂.le
  linarith only [h₄,sq_nonneg (P.q - 1)]

theorem hd : P.h * P.q * P.e < P.d := by
  have h : P.h * P.q * P.K < P.U := by
    apply lt_of_mul_lt_mul_right _ P.qp.le
    linarith only [congrArg (fun z => P.h * z) P.rate,congrArg (fun z => z * P.q) P.unit,
      mul_pos P.rp P.up,congrArg (fun z => z * P.r) P.unit,
      show P.h * (1 + P.q) * (1 - P.h) = P.U * P.r by rw [← P.unit]; rfl]
  apply lt_of_mul_lt_mul_right _ P.kp.le
  linarith only [P.defD,mul_lt_mul_of_pos_right h P.ep,pow_pos P.ep 2]

end Terminal

end
end SPR.N9.Bend

