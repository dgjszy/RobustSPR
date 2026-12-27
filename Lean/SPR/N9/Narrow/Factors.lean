import SPR.N9.Narrow.Probe

/-!
# Factorization of the true even-width ratio
-/

namespace SPR.N9.Billing

noncomputable section

open SplitGain PolePair Normal

namespace Site

variable (S : Site)


def fac (x : ℝ) := 1 - S.B * x
def front := S.δ ^ 2 * (S.E.eval S.a / S.E.eval S.b)
def extra := S.fac S.J / S.fac S.L₁ * S.fac S.Z * S.fac S.N * S.fac S.R₁

theorem facV : S.fac S.V = S.z := rfl
theorem facY : S.fac S.y = S.q := S.yq
theorem fac_pos {x : ℝ} (hx : x ≤ S.V) : 0 < S.fac x :=
  good S.Bp.le S.B1 (hx.trans S.V1.le)
theorem fac_one {x : ℝ} (hx : 0 ≤ x) : S.fac x ≤ 1 := sub_le_self _ (mul_nonneg S.Bp.le hx)
theorem fac_anti {x y : ℝ} (h : x ≤ y) : S.fac y ≤ S.fac x :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left h S.Bp.le) _
theorem fac_step {x : ℝ} (hx : S.a < x) :
    x - S.b = (x - S.a) * S.fac (1 / (x - S.a)) := by
  have h := sub_pos.mpr hx
  rw [fac,mul_sub,mul_one,mul_left_comm,mul_one_div_cancel h.ne',mul_one,B]
  ring

theorem Y_product : S.Y = S.front * S.z ^ 2 * S.fac S.K * S.extra := by
  let D (w : ℝ) := S.L.θ * PolePair.W S.L.u S.L.v w * (S.L.k - w) * (S.L.j - w)*
    (S.L.z - w) * (S.L.N - w) * (S.L.W₄ - w)
  have hp : 0 < D S.a :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos S.L.θp (S.wave S.L.au))
      (sub_pos.mpr S.L.ak)) (sub_pos.mpr S.L.aj)) (sub_pos.mpr S.L.az))
        (sub_pos.mpr S.L.aN)) (sub_pos.mpr S.L.aW₄)
  have hd : D S.b = D S.a * (S.δ ^ 2 * S.z ^ 2 * S.fac S.K * S.fac S.J*
      S.fac S.Z * S.fac S.N * S.fac S.R₁) := by
    unfold D
    rw [S.wave_eq,S.wave_eq,U,U,S.ubs,S.ueq,S.fac_step (S.L.au.trans S.L.uv),
      S.fac_step S.L.ak,S.fac_step S.L.aj,S.fac_step S.L.az,S.fac_step S.L.aN,S.fac_step S.L.aW₄]
    change S.L.θ * (S.δ * ((S.L.v - S.a) * S.fac S.V)) ^ 2 * _ * _ * _ * _ * _ = _
    rw [S.facV]
    ring
  change ((S.L.l - S.a) * S.E.eval S.a / D S.a) / ((S.L.l - S.b) * S.E.eval S.b / D S.b) = _
  rw [hd,S.fac_step S.L.al,mul_assoc,div_div_div_comm,
    mul_div_mul_left _ _ (sub_pos.mpr S.L.al).ne',
    div_eq_mul_inv _ (D S.a / _),inv_div,mul_div_cancel_left₀ _ hp.ne',front,extra]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

end Site

end
end SPR.N9.Billing

