import SPR.N9.Large66.Slope
import SPR.N9.Large66.Reciprocal

/-!
# Keeping the physical ratio through the large-v projection
-/
namespace SPR.N9.Large66
noncomputable section

open Twin66 Twin66.Gaps Short66
variable {G : Gaps} (S : Source G)

def k (G : Gaps) := G.ℓ-G.σ/G.V
def f (G : Gaps) := (G.V+G.X)*(G.V+G.Y)*(1+G.V*k G/2)/(G.V*(G.V+1)^2)

theorem formula :
    estimate (z G) G.ℓ G.σ (9/G.V) G.Y =
      (1-G.σ)*(k G)^2/4 + G.σ*(f G)^2 := by
  have hv := G.vp
  unfold estimate k f
  rw [zY]
  unfold k
  field_simp
  ring

include S

theorem tested_price (ht : 5 ≤ 7*G.H) (hv : 9 ≤ G.V*8) :
    (1-G.σ)*(k G)^2/4 + G.σ*(f G)^2 ≤ price (z G) G.ℓ G.Y := by
  rw [← formula]
  have hh := (clip_lower S .seven (by norm_num [threshold,rank]; linarith only [ht])).trans
    (clip_Y _)
  norm_num [rank] at hh
  exact tested Short66.zp zu ⟨G.lp.le,G.l1.le⟩ ⟨G.sp.le,G.s1.le⟩
    (div_pos (by norm_num) G.vp) ((div_le_iff₀ G.vp).mpr (by linarith only [hv]))
    G.yp (lt_one S.toCoeffs) hh

theorem wk : 2*G.w < k G := by
  unfold k
  linarith only [S.price,G.gp,G.iq]

theorem low_f : G.constant ≤ G.σ*(f G)^2 := by
  let x := (G.V+G.X)*(G.V+G.Y)*(1+G.V*k G/2)/G.V
  have he : G.low ≤ x := by
    have h : (G.V-G.A)/(G.V-G.d) ≤ 1 :=
      (div_le_one (sub_pos.mpr G.dv)).mpr (sub_le_sub_left (G.db.trans G.bA).le _)
    have hp := mul_pos (add_pos G.vp G.xp) (add_pos G.vp G.yp)
    have hw := add_pos one_pos (mul_pos G.vp G.wp)
    unfold low x
    apply div_le_div_of_nonneg_right _ G.vp.le
    linarith only [mul_le_mul_of_nonneg_right h (mul_pos hp hw).le,
      mul_lt_mul_of_pos_left (wk S) (mul_pos hp G.vp)]
  have hh : x/(1+G.V)^2 = f G := by
    unfold x f
    rw [div_div,add_comm 1 G.V]
  exact hh ▸ endpoint_scale he

theorem unit (hv : 9 ≤ G.V*8) : G.unitFee ≤ 1+G.V := by
  have hp : 2*G.w+S.c < 1 := by linarith only [S.price₁,S.kl,G.iq,G.gp,G.l1]
  have hq : G.a*S.κ ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left (S.kl.trans G.l1).le G.ap.le,a1 S.toCoeffs]
  have hc := cp S
  have hh := G.vp
  linarith only [S.fee,mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 1+G.V*S.c),
    mul_lt_mul_of_pos_left hp hh,mul_pos G.sp G.wp,mul_pos G.wp
      (show 0 < G.V-1 by linarith only [hv])]

end
end SPR.N9.Large66
