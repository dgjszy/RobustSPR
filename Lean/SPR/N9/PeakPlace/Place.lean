import SPR.N9.PeakPlace.Maximum

/-!
# Consequences of the failed harmonic radius inequality
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

/-- Failure of the strict harmonic bound is allowed to be equality. -/
structure Place extends Box where
  t : ℝ
  jt : j < t
  tl : t < l
  kp : 0 < toBox.K t
  peak : IsLocalMax (fun z => toBox.K z/toBox.ref z) t
  fail : L.p*(h+j) ≤ 2*L.m*h*j

namespace Place
variable (P : Place)

theorem tp : 0 < P.t := P.jp.trans P.jt
theorem ht : P.h < P.t := P.hj.trans P.jt
theorem yt : P.y < P.t := P.yh.trans P.ht
theorem xt : P.x < P.t := P.xy.trans P.yt
theorem dt : P.d < P.t := P.dj.trans P.jt
theorem st : P.s < P.t := P.sd.trans P.dt
theorem ct : P.c < P.t := P.cs.trans P.st
theorem rt : P.r < P.t := P.rc.trans P.ct
theorem τt : P.τ < P.t := P.τr.trans P.rt
theorem tz : P.t < P.z := P.tl.trans P.lz
theorem mp : 0 < P.L.m := by
  have := (mul_pos P.L.pp (add_pos P.hp P.jp)).trans_le P.fail
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (pos_of_mul_pos_left
    (by linarith : 0 < P.L.m*2*P.h*P.j) P.jp.le) P.hp.le) (by norm_num)
theorem radius : P.L.p < P.L.m*P.j := by
  apply lt_of_mul_lt_mul_right _ (add_pos P.hp P.jp).le
  refine P.fail.trans_lt ?_
  linarith only [mul_pos (mul_pos P.mp P.jp) (sub_pos.mpr P.hj)]
theorem mj : P.L.m < P.j :=
  lt_of_mul_lt_mul_left (by linarith only [P.radius,P.L.bound P.mp.le] :
    P.L.m*P.L.m < P.L.m*P.j) P.mp.le
theorem lp : 0 < P.L.val P.t :=
  (sq_pos_of_pos (sub_pos.mpr (P.mj.trans P.jt))).trans_le (P.L.lower P.mp.le P.t)

theorem sp : 0 < P.S P.t := by
  have := P.lp
  have := P.tp
  have := P.Λp
  have := sub_pos.mpr P.xt
  have := sub_pos.mpr P.yt
  have := sub_pos.mpr P.τt
  unfold Box.S
  positivity

theorem scale {y : ℝ} (hy : P.h ≤ y) (ht : y ≤ P.t) :
    P.L.val y * P.t^2 ≤ P.L.val P.t * y^2 := by
  have h1 : P.L.p*(y+P.t) ≤ 2*P.L.m*y*P.t := by
    have hh := mul_le_mul_of_nonneg_right P.fail (mul_pos (P.hp.trans_le hy) P.tp).le
    have h2 := mul_nonneg (mul_nonneg (mul_pos P.L.pp P.hp).le (P.hp.trans_le hy).le)
      (sub_nonneg.mpr P.jt.le)
    have h3 := mul_nonneg (mul_pos (mul_pos P.L.pp P.jp) P.tp).le (sub_nonneg.mpr hy)
    apply le_of_mul_le_mul_left _ (mul_pos P.hp P.jp)
    linarith only [hh,h2,h3]
  unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht)]

end Place
end
end SPR.N9.PeakPlace
