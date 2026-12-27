import SPR.N8.Lower445.Position

/-!
# Monotonicity of the same odd width gives both normalized tests
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound

open Terminal445

namespace End

variable {B : Reading} (L : End B)

theorem improve {t : ℝ} (hp : 0 < B.atT t) (ht : B.atT t ≤ L.p)
    (h : 0 < B.P.H (B.atT t) + B.P.D (B.atT t)) :
    low B.G t < low B.G (1 / L.v) := by
  have hl := B.data.monoD hp ht
  have he := B.axisH (1 / L.v)
  rw [L.endpoint] at he
  apply lt_of_mul_lt_mul_left _ B.Hneg.le
  rw [neg_mul, neg_mul, ← B.axisH, ← he]
  linarith only [hl, h, L.negative]

theorem early : low B.G (-B.G.w) < low B.G (1 / L.v) := by
  have he : B.atT (-B.G.w) = B.P.w := by rw [Basis.atT, mul_neg, B.w]; ring
  have ha := B.P.thirdEq.symm.trans_gt B.P.Ew
  apply L.improve
  · rw [he]
    exact B.P.wp
  · rw [he]
    exact (B.P.ws.trans L.sp).le
  · rw [he]
    exact pos_of_mul_pos_right ha B.P.Tw.le

theorem locate {q e : ℝ} (h : e * (q - B.P.s) = B.R) (he : 0 < e) :
    B.atT (1 / e) = q := by
  rw [Basis.atT, mul_one_div, ← h, mul_div_cancel_left₀ _ he.ne']
  ring

theorem increase : StrictMono B.atT :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h B.rp) _

theorem middle (t : ℝ) (hd : 1 / B.G.d ≤ t) (hx : t ≤ 1 / B.G.K) :
    low B.G t < low B.G (1 / L.v) := by
  have h₁ := (increase (B := B)).monotone hd
  have h₂ := (increase (B := B)).monotone hx
  rw [locate B.d B.G.dp] at h₁
  rw [locate B.K B.G.Kp] at h₂
  have hp := B.P.sd.trans_le h₁
  exact L.improve (B.sp.trans hp) (h₂.trans (B.P.bh.trans_lt (B.P.hj.trans L.jp)).le)
    (L.across _ h₁ h₂)

def trace : Trace B.profile :=
  ⟨L.v, L.lv, L.vj, L.vN, L.Ny, L.main, L.early, L.middle⟩

end End

end
end SPR.N8.Lower445
