import SPR.N8.Window445.Compare

/-!
# A single estimate for the positive projection and the last residual
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445

namespace Sample

variable {P : Profile} (S : Sample P)

def factor := P.lam₀ * P.G.U * P.G.i * P.M / (P.G.s*S.β*P.G.t^2*P.G.J)
def value (d : ℝ) := P.G.k^2 * (1-d/S.u^2)
def lossAt (d : ℝ) := 1-d/S.u^2

theorem factorp : 0 < S.factor := div_pos
  (mul_pos (mul_pos (mul_pos P.lamp P.G.Up) P.G.ip) P.Mp)
  (mul_pos (mul_pos (mul_pos P.G.sp S.bp) (sq_pos_of_pos P.G.tpos)) P.G.Jpos)

theorem charge :
    P.V ≤ S.R * P.n * (S.factor * P.G.k^2) := by
  have hs := P.G.sp
  have hb := S.bp
  have ht := P.G.tpos
  have hj := P.G.Jpos
  rw [R,factor]
  field_simp
  linarith only [P.upperV]

/-- The positive part can be taken after multiplying by k². -/
theorem bill {d h : ℝ} (hp : 0 ≤ h) (hh : S.value d ≤ h) :
    P.V*S.lossAt d ≤ S.R * P.n * (S.factor*h) := by
  rcases le_total (S.lossAt d) 0 with hu|hu
  · exact (mul_nonpos_of_nonneg_of_nonpos P.Vp.le hu).trans
      (mul_nonneg (mul_pos S.Rp P.np).le (mul_nonneg S.factorp.le hp))
  refine (mul_le_mul_of_nonneg_right S.charge hu).trans ?_
  rw [mul_assoc (S.R*P.n), mul_assoc S.factor]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh S.factorp.le)
    (mul_pos S.Rp P.np).le

theorem vq : S.v ≤ S.q := by
  rw [S.v_eq,q]
  exact sub_le_sub_left (div_le_div_of_nonneg_left S.Rp.le P.G.Jpos P.Jn.le) _

theorem demand (H : S.Valid) : S.R*(2*P.U-S.R) ≤ P.V*S.lossAt S.D₁ := by
  have h : S.D₁*P.V ≤ S.u^2*S.loss :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.vq S.Dp.le) P.Vp.le).trans H
  rw [loss] at h
  rw [lossAt,mul_sub P.V,mul_one,← mul_div_assoc]
  have hu := sq_pos_of_pos S.up
  rw [le_sub_comm, div_le_iff₀ hu]
  linarith only [h]

theorem pay (H : S.Valid) {h : ℝ} (hp : 0 ≤ h) (hh : S.value S.D₁ ≤ h) :
    2*P.U ≤ S.R + P.n * (S.factor*h) := by
  apply le_of_mul_le_mul_left _ S.Rp
  linarith only [(S.demand H).trans (S.bill hp hh)]

theorem projection (H : S.Valid) {h : ℝ} (hp : 0 ≤ h) (hh : S.value S.D₁ ≤ h) :
    2*max P.ξ 0 ≤ S.β*P.G.v + S.factor*h := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_zero, max_le_iff]
  refine ⟨?_, add_nonneg (mul_pos S.bp P.G.vp).le (mul_nonneg S.factorp.le hp)⟩
  rw [Projection445.Profile.ξ,← mul_div_assoc,div_le_iff₀ P.np]
  have he : S.R/P.n ≤ S.β*P.G.v := by
    have hx := S.vq
    rw [v,q] at hx
    linarith only [hx]
  linarith only [S.pay H hp hh,(div_le_iff₀ P.np).mp he]

end Sample

end
end SPR.N8.Window445
