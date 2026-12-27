import SPR.N9.Pole44.Joint
import SPR.N9.Pole44.Finance

/-!
# Gain at the refined early reading
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8.Scale44
namespace Tests
variable {G : Geometry} {σ : ℝ} (A : Tests G σ)
include A

theorem spend :
    span G + G.H/(G.m*G.l₀)*(1+(G.a-G.b)*span G) ≤ G.B^2/G.z := by
  have hb := G.bp
  have hl := G.lp'
  have hu := G.up
  have he : G.H/(G.m*G.l₀) = G.q/G.b := by
    unfold Geometry.H Geometry.m
    field_simp
  rw [he]
  have h : G.z*(G.m0+G.q/G.b*(1+(G.a-G.b)*G.m0)) < G.B :=
    sub_pos.mp (G.offset_identity.trans_gt
      (mul_pos (mul_pos G.zp G.m0p) (sub_pos.mpr G.B1)))
  rw [le_div_iff₀ G.zp,mul_comm _ G.z]
  have hs : G.B ≤ G.B^2 := by rw [pow_two]; exact le_mul_of_one_le_left G.Bp.le G.B1.le
  refine le_trans ?_ (h.le.trans hs)
  exact mul_le_mul_of_nonneg_left (add_le_add A.more.le (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left A.more.le (sub_nonneg.mpr G.ba.le)) _)
    (div_pos G.qp G.bp).le)) G.zp.le

theorem gain :
    (1-G.i)/G.i * (span G+G.H/(G.m*G.l₀)*(1+(G.a-G.b)*span G)) ≤ G.amp :=
  mul_le_mul_of_nonneg_left A.spend (div_pos (sub_pos.mpr G.i1) G.ip).le

theorem short : G.z * span G < 1 :=
  (mul_lt_mul_of_pos_left A.more G.zp).trans G.m0z

theorem kP : G.k < G.P σ := lt_add_of_pos_right _ (mul_pos G.vp A.pos)
theorem Pbound : G.P σ ≤ 1 + G.v :=
  add_le_add G.kl.le (mul_lt_of_lt_one_right G.vp A.lt).le

theorem scaled :
    27 * (G.amp*(1-G.z*G.H)*G.l₀*G.J) * (G.t*G.δ) <
      4 * (G.F*G.H*(1-G.b)) * (G.P σ)^3 := by
  apply lt_of_mul_lt_mul_left _ G.lp'.le
  have h := A.upper
  unfold Geometry.g at h
  linarith only [h]

theorem scaled_raw :
    G.amp*(1-G.z*G.H)*G.l₀*G.J * (G.t*G.δ) <
      G.F*G.H*(1-G.b)*G.k^2 * (G.P σ-G.k) := by
  apply lt_of_mul_lt_mul_left _ G.lp'.le
  have h := A.raw
  unfold Geometry.g at h
  linarith only [h]

end Tests
end
end SPR.N9.Pole44
