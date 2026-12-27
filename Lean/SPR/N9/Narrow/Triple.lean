import Mathlib.Tactic

/-!
# Products with a cost and a logarithmic derivative
-/

namespace SPR.N9.Narrow

noncomputable section


/-- Multipliers compose by multiplication while costs and rates add. -/
@[ext] structure Triple where
  fee : ℝ
  mul : ℝ
  rate : ℝ

namespace Triple

instance : CommMonoid Triple where
  one := ⟨0,1,0⟩
  mul u v := ⟨u.fee + v.fee,u.mul * v.mul,u.rate + v.rate⟩
  one_mul u := by change mk (0 + u.fee) (1 * u.mul) (0 + u.rate) = _; simp
  mul_one u := by change mk (u.fee + 0) (u.mul * 1) (u.rate + 0) = _; simp
  mul_assoc u v w := by
    change mk (u.fee + v.fee + w.fee) (u.mul * v.mul * w.mul) (u.rate + v.rate + w.rate) =
      mk (u.fee + (v.fee + w.fee)) (u.mul * (v.mul * w.mul)) (u.rate + (v.rate + w.rate))
    rw [add_assoc,mul_assoc,add_assoc]
  mul_comm u v := by
    change mk (u.fee + v.fee) (u.mul * v.mul) (u.rate + v.rate) =
      mk (v.fee + u.fee) (v.mul * u.mul) (v.rate + u.rate)
    rw [add_comm,mul_comm,add_comm u.rate]

variable (u v : Triple)

@[simp] theorem fee_one : (1 : Triple).fee = 0 := rfl
@[simp] theorem mul_one' : (1 : Triple).mul = 1 := rfl
@[simp] theorem rate_one : (1 : Triple).rate = 0 := rfl
@[simp] theorem fee_prod : (u * v).fee = u.fee + v.fee := rfl
@[simp] theorem mul_prod : (u * v).mul = u.mul * v.mul := rfl
@[simp] theorem rate_prod : (u * v).rate = u.rate + v.rate := rfl

end Triple

end
end SPR.N9.Narrow

