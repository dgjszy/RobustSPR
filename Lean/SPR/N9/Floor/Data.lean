import SPR.N9.Bend.LastGap

/-!
# Scalar data after moving the farthest root to zero
-/
namespace SPR.N9.Floor
noncomputable section

/-- D is lowered to 1 − (1 − h)², with B lowered to h. -/
structure Data where
  h : ℝ
  X : ℝ
  U : ℝ
  C : ℝ
  b : ℝ
  E : ℝ
  hp : 0 < h
  h1 : h < 1
  X1 : 1 < X
  XU : X < U
  UC : U < C
  Cb : C < b
  bE : b < E
  inv : 1 / X - 1 / E < 1 / h - 1
  price : h * (1 / (E - h) + (C - X) / ((X - h) * (C - h))) < 1
  third : (U - h)^2 * (E - U) * (X + 1 - X / E) <
    (C - U) * (U - 1 + (1 - h)^2) * U * E
  second : (b - 1) * (b - X) * (b - h) <
    (b - C) * (b - 1 + (1 - h)^2) * b

namespace Data
variable (P : Data)
def r := 1 - P.h
def base (t : ℝ) := t - 1 + P.r^2
def W (t : ℝ) := 1 - P.r * P.h * (t - 1) / P.base t
def K := P.U * P.base P.U / (P.U - P.h)^2
def e := 1 - P.U / P.E
def d := (P.U + P.e) * P.e / P.K
def q := (P.U - P.h) / P.h

theorem rp : 0 < P.r := sub_pos.mpr P.h1
theorem U1 : 1 < P.U := P.X1.trans P.XU
theorem b1 : 1 < P.b := P.U1.trans (P.UC.trans P.Cb)
theorem E1 : 1 < P.E := P.b1.trans P.bE
theorem Xp : 0 < P.X := one_pos.trans P.X1
theorem Up : 0 < P.U := one_pos.trans P.U1
theorem Ep : 0 < P.E := one_pos.trans P.E1
theorem UE : P.U < P.E := P.UC.trans (P.Cb.trans P.bE)
theorem XC : P.X < P.C := P.XU.trans P.UC
theorem hX : P.h < P.X := P.h1.trans P.X1
theorem hu : P.h < P.U := P.h1.trans P.U1
theorem ep : 0 < P.e := sub_pos.mpr ((div_lt_one P.Ep).mpr P.UE)
theorem e1 : P.e < 1 := sub_lt_self _ (div_pos P.Up P.Ep)
theorem bp {t : ℝ} (h : 1 < t) : 0 < P.base t :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr h) (sq_nonneg _)
theorem Kp : 0 < P.K :=
  div_pos (mul_pos P.Up (P.bp P.U1)) (pow_pos (sub_pos.mpr P.hu) 2)
theorem K1 : 1 < P.K := by
  rw [K,lt_div_iff₀ (pow_pos (sub_pos.mpr P.hu) 2)]
  unfold base r
  linarith only [mul_pos (sub_pos.mpr P.U1) (pow_pos P.hp 2)]
theorem dp : 0 < P.d := div_pos (mul_pos (add_pos P.Up P.ep) P.ep) P.Kp
theorem loss : P.E * (1 - P.e) = P.U := by rw [e,sub_sub_cancel,mul_div_cancel₀ _ P.Ep.ne']
theorem rate : P.K * P.q^2 = (1 + P.q) * (P.q - (1 - P.h)) := by
  have hh := P.hp
  have hu := sub_pos.mpr P.hu
  unfold K q base r
  field_simp
  ring

end Data
end
end SPR.N9.Floor
