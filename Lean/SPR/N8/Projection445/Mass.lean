import SPR.N8.Projection445.Prices

/-!
# A common effective scale for the first and last weak even roots
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

open Shared44.Shape

/-- The ratio equals one when the initial contact is at zero.
Here it is strictly smaller, and no limit argument is used in its definition. -/
def scale := (1 - P.G.Δ) / P.G.p

theorem scale_pos : 0 < P.scale := div_pos (sub_pos.mpr P.G.D1) P.G.pp
theorem scale_lt : P.scale < 1 := (div_lt_one P.G.pp).mpr (sub_lt_sub_left P.G.Dp _)

theorem base : P.G.p = P.r / P.G.s := by
  have hs := P.G.sp
  unfold Geometry.p r
  field_simp

theorem kappa : P.G.k * P.κ = P.G.t := by
  have hs := P.G.xp
  unfold Geometry.k κ
  field_simp

/-- Read the mass at the first root before discarding either true odd factor. -/
theorem mass :
    P.V * (P.G.t * P.G.J ^ 2 * (1 + P.G.K) * (1 + P.G.N)) =
    P.lam₀ / P.G.s * P.scale ^ 2 * P.G.i * P.G.U * P.G.k ^ 2 * P.n := by
  let G := P.G
  have hh := P.Q.mass P.A
  have hv := P.unit
  have hh' := congrArg (fun x => x * P.V) hh
  dsimp only at hh'
  rw [mul_assoc _ _ P.V, mul_assoc _ _ P.V, hv, mul_one] at hh'
  have hs := G.pp
  have hi := G.ip
  have hu := G.Up
  have hj := G.jp
  have hy := G.yp
  have hd := G.dp
  have ht := sub_pos.mpr G.i1
  have he : P.lam₀ / G.s = G.p / (1 - G.i) := by
    rw [lam₀, div_right_comm, ← P.base]
  rw [he, scale, Geometry.k, n, Geometry.J, Geometry.t]
  unfold ratio at hh'
  dsimp only [G] at *
  field_simp at hh' ⊢
  linarith only [hh']

theorem reserve :
    1 ≤ (1 + P.G.K) * P.G.J * ((1 + P.G.N) * P.M) := by
  have hk : 1 ≤ (1 + P.G.K) * P.G.J := by
    rw [Geometry.J, mul_one_div, one_le_div (add_pos zero_lt_one P.G.yp)]
    exact add_le_add_right P.G.yK.le _
  have hn : 1 ≤ (1 + P.G.N) * P.M := by
    rw [M, mul_one_div, one_le_div (add_pos zero_lt_one P.G.lp)]
    exact add_le_add_right P.G.lN _
  exact one_le_mul_of_one_le_of_one_le hk hn

/-- The quadratic mass estimate retains both projection denominators. -/
theorem upperV :
    P.V * P.G.s * P.G.t * P.G.J ≤
      P.lam₀ * P.G.i * P.G.U * P.G.k ^ 2 * P.M * P.n := by
  let G := P.G
  calc
    _ ≤ P.V * G.s * G.t * G.J * ((1 + G.K) * G.J * ((1 + G.N) * P.M)) :=
      le_mul_of_one_le_right (mul_pos (mul_pos (mul_pos P.Vp G.sp) G.tpos) G.Jpos).le P.reserve
    _ = (P.V * (G.t * G.J ^ 2 * (1 + G.K) * (1 + G.N))) * G.s * P.M := by ring
    _ = P.lam₀ * G.i * G.U * G.k ^ 2 * P.M * P.n * P.scale ^ 2 := by
      rw [P.mass]
      have h := P.G.sp
      dsimp only [G]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (mul_pos (mul_pos (mul_pos
      (mul_pos (mul_pos P.lamp G.ip) G.Up) (sq_pos_of_pos G.kp)) P.Mp) P.np).le
      (pow_le_one₀ P.scale_pos.le P.scale_lt.le)

end Profile

end
end SPR.N8.Projection445
