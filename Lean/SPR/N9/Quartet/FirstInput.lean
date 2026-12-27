import SPR.N9.Quartet.Conversion

/-!
# Use the same measured gain in the two strict inequalities
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


open Seal Cross.Cone

def core := C M.m M.p M.Q M.t

theorem core_pos (ht : 0 < M.t) : 0 < M.core := by
  have hp := M.pp
  have hm := M.mp
  have hq := M.Qp
  simp only [core,C,N,Nat.cast_ofNat,Nat.cast_one]
  positivity

theorem core_bound (h : M.p * M.T < M.t) : M.m * M.B * (1 + M.J) < M.r * M.core := by
  have hm := M.mp
  have hp := M.pp
  have he := M.other
  unfold Scalar.loose at he
  field_simp at he
  unfold B l core C Q
  simp only [N,Nat.cast_ofNat,Nat.cast_one]
  linarith only [he,mul_lt_mul_of_pos_right h (mul_pos (mul_pos M.rp hp)
    (add_pos zero_lt_one (mul_pos hp M.qp)))]

theorem purchase (h : M.p * M.T < M.t) :
    L M.p M.Q M.B M.l M.d < M.core * M.l * M.U := by
  have hm := M.mp
  have hp := mul_pos (mul_pos M.pp M.Qp) M.lp
  unfold L U d
  simp only [N,Nat.cast_ofNat]
  field_simp
  linarith only [mul_lt_mul_of_pos_right (M.core_bound h) hp]

theorem first_sign (hm : M.m ≤ 2) (h : M.p * M.T < M.t) :
    8 * L M.p M.Q M.B M.l M.d * M.G < 2 * M.d * C M.m M.p M.Q M.t * (8 + 17 * M.Q) := by
  have ht := (mul_pos M.pp M.tp).trans h
  change _ < 2 * M.d * M.core * (8 + 17 * M.Q)
  unfold d
  have hh := M.purchase h
  unfold d at hh
  linarith only [mul_lt_mul_of_pos_right hh M.Gp,
    mul_lt_mul_of_pos_left (M.scaled_one hm) (mul_pos (M.core_pos ht) M.lp)]

theorem second_sign (h : M.p * M.T < M.t) :
    L M.p M.Q M.B M.l M.d < C M.m M.p M.Q M.t * (2 * M.d + (M.p + M.t) * M.Q * M.Y * M.l) := by
  have ht := (mul_pos M.pp M.tp).trans h
  refine (M.purchase h).trans ?_
  change _ < M.core * (2 * M.d+_)
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ (M.core_pos ht)
  unfold d
  linarith only [mul_lt_mul_of_pos_left (M.scaled_two h) M.lp]

end Model
end
end SPR.N9.Quartet

