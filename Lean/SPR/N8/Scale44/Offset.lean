import SPR.N8.Scale44.Room

/-!
# The same displacement gain at b and at s
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

namespace Geometry

variable (G : Geometry)

/-- Gain from retaining the true first double root. -/
def B := G.z*G.q/G.b*((1-G.b*G.Δ)/(1-G.Δ))
def amp := (1-G.i)/G.i*(G.B^2/G.z)
def g := G.amp*G.l₀^2

theorem zpq : G.z * G.q / G.b = (G.s - 1) / (G.s - G.b) := by
  have hz := G.zp
  have hb := G.bp
  have hs := sub_pos.mpr G.bs
  unfold q
  field_simp

theorem lq : (1 - G.z * G.q) = (1 - G.b) * G.s / (G.s - G.b) := by
  have hz := G.zp
  have hs := sub_pos.mpr G.bs
  unfold q
  field_simp
  ring

theorem pq : G.p * (1 - G.z * G.q) = G.z * G.q * (1 - G.b) / G.b := by
  have hz := G.zp
  have hs := sub_pos.mpr G.bs
  have hb := G.bp
  have ht := G.sp
  rw [G.lq,p,q]
  field_simp

theorem B1 : 1 < G.B := by
  rw [B,G.zpq,div_mul_div_comm]
  have he := (div_lt_iff₀ G.sp).mp G.Dp
  rw [one_lt_div (mul_pos (sub_pos.mpr G.bs) (sub_pos.mpr G.D1))]
  linarith only [mul_pos (sub_pos.mpr G.b1) (sub_pos.mpr he)]

theorem Bp : 0 < G.B := zero_lt_one.trans G.B1

theorem amp_pos : 0 < G.amp :=
  mul_pos (div_pos (sub_pos.mpr G.i1) G.ip) (div_pos (sq_pos_of_pos G.Bp) G.zp)

theorem gp : 0 < G.g := mul_pos G.amp_pos (sq_pos_of_pos G.lp')

theorem B_s : G.B * (1 - G.Δ) < G.p := by
  have ht := sub_pos.mpr G.D1
  have hs := sub_pos.mpr G.bs
  have hp := G.sp
  have he := (div_lt_iff₀ G.sp).mp G.Dp
  rw [B,G.zpq,mul_assoc,div_mul_cancel₀ _ ht.ne',p]
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr G.s1) G.bp) (sub_pos.mpr he)]

theorem offset_identity :
    G.B - G.z * (G.m0 + G.q / G.b * (1 + (G.a - G.b) * G.m0)) = G.z * G.m0 * (G.B - 1) := by
  have h := sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1)
  have h' : 0 < 1-G.Δ*G.a := by rwa [mul_comm]
  have hb := G.bp
  have ht := sub_pos.mpr G.D1
  unfold B m0
  field_simp
  unfold a
  ring

theorem m0p : 0 < G.m0 := div_pos G.Δp
  (sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1))

theorem m0z : G.z * G.m0 < 1 := by
  have h := sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1)
  rw [m0,← mul_div_assoc,div_lt_one h,a]
  linarith only [G.D1]

theorem base : 1 < G.B ^ 2 := one_lt_pow₀ G.B1 (by decide)

theorem g₁ : G.l₀ ^ 2 ≤ G.g * G.i := by
  have hi := G.ip
  have hz := G.zp
  have hl := G.lp'
  unfold g amp
  field_simp
  linarith only [G.ia,mul_pos (sub_pos.mpr G.i1) (sub_pos.mpr G.base),G.az]

theorem g₂ : G.l₀ ^ 2 * (1 - G.i) / G.b ≤ G.g * G.i := by
  have hi := G.ip
  have hz := G.zp
  have hb := G.bp
  have hl := G.lp'
  have he := sub_pos.mpr G.i1
  unfold g amp
  field_simp
  exact G.zb.le.trans (le_mul_of_one_le_right G.bp.le G.base.le)

end Geometry

end
end SPR.N8.Scale44
