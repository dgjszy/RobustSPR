import SPR.N8.Terminal445.PoleFactor

/-!
# Raising each intermediate pole to its true odd root
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

private theorem twice {x y u v : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (hu : x ≤ u) (hv : x * (v - u) ≤ 2 * (y - x) * x) :
    x ^ 2 * v ≤ y ^ 2 * u := by
  have h := mul_le_mul_of_nonneg_left hv hx
  linarith only [h, mul_nonneg (sq_nonneg (y - x)) (hx.trans hu),
    mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hy)) (sub_nonneg.mpr hu)]

theorem raise {x y u v : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hu : x ≤ u) (hv : v - u = 2 * (y - x)) :
    T.f x ^ 2 * T.f v ≤ T.f y ^ 2 * T.f u := by
  have hu' := hx.trans_le hu
  have hy' := hx.trans_le hy
  have huv : u ≤ v := by linarith only [hv, hy]
  have hv' := hu'.trans_le huv
  have hyv : y ≤ v := by linarith only [hu, hy, hv]
  refine twice (T.fp hx).le (T.mono hx hy) (T.mono hx hu) ?_
  rw [mul_comm (T.f x), T.diff hv' hu', T.diff hy' hx, hv, mul_assoc 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (T.fp hx).le
  have hz := T.zp
  have hh := T.small
  have hd := sub_nonneg.mpr hy
  gcongr

def G := 1 + 2 * T.a + 2 * T.b - T.D

theorem Gp : 0 < T.G := by
  unfold G
  linarith only [T.DB.trans T.Bb, T.ap, T.bp]

theorem move :
    (T.f T.B * T.f T.A) ^ 2 * T.f T.G ≤
    (T.f T.b * T.f T.a) ^ 2 * T.f T.J := by
  let u := 1 + 2 * T.A + 2 * T.B - T.D
  let v := 1 + 2 * T.a + 2 * T.B - T.D
  have hu : T.A ≤ u := by unfold u; linarith only [T.DB, T.Ap, T.Bp]
  have hv : T.B ≤ v := by unfold v; linarith only [T.DB, T.ap]
  have h₁ := T.raise T.Ap T.Aa.le hu (show v - u = 2 * (T.a - T.A) by unfold u v; ring)
  have h₂ := T.raise T.Bp T.Bb.le hv (show T.G - v = 2 * (T.b - T.B) by unfold G v; ring)
  have h₃ := T.mono (T.Ap.trans_le hu) (show u ≤ T.J from T.slope.le)
  rw [mul_pow, mul_pow]
  linear_combination T.f T.A ^ 2 * h₂ + T.f T.b ^ 2 * h₁ +
    (T.f T.b * T.f T.a) ^ 2 * h₃

theorem key :
    P.Z₁ * (T.f T.D * T.f T.G) ≤ P.dist * (T.f T.b * T.f T.a) := by
  apply le_of_mul_le_mul_right _ (mul_pos (T.fp T.Jp)
    (mul_pos (T.fp T.bp) (T.fp T.ap)))
  calc
    _ = P.Z₁ * (T.f T.D * T.f T.J * T.f T.b * T.f T.a) * T.f T.G := by ac_rfl
    _ = P.dist * ((T.f T.B * T.f T.A) ^ 2 * T.f T.G) := by rw [T.combined, mul_assoc]
    _ ≤ P.dist * ((T.f T.b * T.f T.a) ^ 2 * T.f T.J) :=
      mul_le_mul_of_nonneg_left T.move P.dist_pos.le
    _ = _ := by rw [sq]; ac_rfl

end Trace

end
end SPR.N8.Terminal445
