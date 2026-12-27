import SPR.N8.Terminal445.Symmetric

/-!
# Bounding the contact length by the mean pole
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

private theorem harmonic {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    2 * (1 + (a + b) / 2) ≤ ((1 + a) / (a + u * (1 + a)) + (1 + b) / (b + u * (1 + b))) *
      ((a + b) / 2 + u * (1 + (a + b) / 2)) := by
  field_simp
  linear_combination (1 + u) * sq_nonneg (a - b)

theorem w_rate {e : ℝ} (he : T.v < e) :
    e / (1 + P.G.w * e) =
    T.v * ((1 + pole T.v e) / (pole T.v e + P.G.w * T.v * (1 + pole T.v e))) := by
  have hv := T.vp
  have hw := P.G.wp
  have hp := hv.trans he
  have hq := sub_pos.mpr he
  have hx : 0 < pole T.v e := div_pos hv hq
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  unfold pole
  field_simp
  ring

theorem tilt : (2 * P.G.i - 3 * P.G.w) * T.v * (1 + T.s) < T.s := by
  have h₀ := positive (P := P)
  rw [T.w_rate T.vK, T.w_rate T.vN, ← mul_add, add_comm (_ / _) (_ / _)] at h₀
  have h₁ := harmonic T.ap T.bp (mul_pos P.G.wp T.vp)
  have h₂ := mul_lt_mul_of_pos_right h₀ (add_pos T.sp
    (mul_pos (mul_pos P.G.wp T.vp) (add_pos zero_lt_one T.sp)))
  unfold s at h₂ ⊢
  unfold a b at h₁ h₂ ⊢
  have hw := sub_pos.mpr P.G.wi
  have hv := T.vp
  linear_combination h₂ + (P.G.i - P.G.w) * T.v * h₁

theorem length {u : ℝ} (hu : 0 < u) (hi : u ≤ 10 * (2 * P.G.i - 3 * P.G.w)) :
    T.l ≤ Cap445.maxLen u T.s := by
  have hs := T.sp
  have hv := T.vp
  rw [l, Cap445.maxLen, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 10 * T.tilt + T.v * (1 + T.s) * hi

theorem product {u : ℝ} (hi : u ≤ 10 * (2 * P.G.i - 3 * P.G.w)) :
    T.l * u * T.t ≤ 20 := by
  have hg : u ≤ 20 * (P.G.i - P.G.w) := by linarith only [hi, P.G.wp]
  rw [l]
  have hv := T.vp
  have ht := T.tp
  field_simp
  linear_combination 20 * T.eval_w + T.v * T.t * hg + 20 * T.v * P.G.i1

theorem weight {u : ℝ} (hi : u ≤ 10 * (2 * P.G.i - 3 * P.G.w)) :
    u * T.l * (1 - T.σ) ≤ 20 * T.σ * (1 - T.l) := by
  have hv := T.vp
  have hp := P.G.ip
  unfold l σ
  field_simp
  linear_combination hi + 30 * P.G.wp

end Trace

end
end SPR.N8.Terminal445
