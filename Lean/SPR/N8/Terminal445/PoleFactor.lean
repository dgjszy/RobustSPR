import SPR.N8.Terminal445.Trace

/-!
# One common factor for every reciprocal-root difference
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

/-- This function is increasing and concave on the positive ray. -/
def f (e : ℝ) := (e + T.l) / (1 + T.z * e)

theorem fp {e : ℝ} (h : 0 < e) : 0 < T.f e :=
  div_pos (add_pos h T.lp) (add_pos zero_lt_one (mul_pos T.zp h))

theorem small : 0 < 1 - T.z * T.l :=
  sub_pos.mpr ((mul_lt_of_lt_one_right T.zp T.l1).trans T.z1)

theorem diff {e r : ℝ} (he : 0 < e) (hr : 0 < r) :
    T.f e - T.f r =
    (e - r) * (1 - T.z * T.l) / ((1 + T.z * e) * (1 + T.z * r)) := by
  have hp := T.zp
  unfold f
  field_simp
  ring

theorem mono {e r : ℝ} (he : 0 < e) (hr : e ≤ r) : T.f e ≤ T.f r := by
  rw [← sub_nonneg, T.diff (he.trans_le hr) he]
  have hp := T.zp
  have hu := he.trans_le hr
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr) T.small.le) (by positivity)

theorem factor {e : ℝ} (he : T.v < e) :
    (P.M - 1 / (1 + e)) * T.f (pole T.v e) = P.M * T.l := by
  have hv := T.vp
  have hl := P.G.lp
  have hp := T.vp.trans he
  have hd := sub_pos.mpr he
  have hz := T.zp
  have ha : 0 < pole T.v e := div_pos hv hd
  rw [f, ← mul_div_assoc, div_eq_iff (add_pos zero_lt_one (mul_pos hz ha)).ne']
  unfold z l pole Profile.M
  field_simp
  ring

theorem mult : 0 < P.M * T.l := mul_pos P.Mp T.lp

theorem at_tail :
    P.tail * (T.f T.D * T.f T.J * T.f T.b * T.f T.a) = (P.M * T.l) ^ 4 := by
  unfold Profile.tail Profile.realK Profile.realN Geometry.t Profile.n D J b a
  rw [mul_mul_mul_comm _ _ _ (T.f (pole T.v P.G.N)), T.factor T.vN,
    mul_mul_mul_comm _ _ _ (T.f (pole T.v P.G.K)), T.factor T.vK,
    mul_mul_mul_comm _ _ _ (T.f (pole T.v P.G.j)), T.factor T.vd, T.factor T.vj]
  ring

theorem at_middle :
    ((P.M - P.κ) * (P.M - P.G.J)) ^ 2 * (T.f T.B * T.f T.A) ^ 2 = (P.M * T.l) ^ 4 := by
  rw [← mul_pow, mul_mul_mul_comm, Profile.κ, Geometry.J, B, A,
    T.factor T.vx, T.factor T.vy]
  ring

theorem Jp : 0 < T.J := div_pos T.vp (sub_pos.mpr T.vj)

theorem combined :
    P.Z₁ * (T.f T.D * T.f T.J * T.f T.b * T.f T.a) =
    P.dist * (T.f T.B * T.f T.A) ^ 2 := by
  rw [Profile.Z₁, div_mul_eq_mul_div, div_eq_iff P.sep_pos.ne',
    mul_assoc, T.at_tail, ← T.at_middle]
  ring

end Trace

end
end SPR.N8.Terminal445
