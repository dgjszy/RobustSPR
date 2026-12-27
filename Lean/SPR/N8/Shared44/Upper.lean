import SPR.N8.Shared44.Factors

/-!
# Comparison of the upper even quartic at b and s

The sign at the second root f is left unrestricted. First bound its
factor from above by a positive quantity.
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Basis

variable (B : Basis)

private theorem upper_pair :
    (B.P.s - B.P.ρ) * (B.P.s - B.P.f) <
    ((B.P.b - B.P.ρ) * (B.P.f - B.P.b)) * (B.G.i / (B.G.i - B.G.b)) *
      (B.G.w / (B.G.b - B.G.w)) := by
  have hr := B.P.re.trans B.P.eb
  have hf := B.P.bw.trans B.P.wf
  have hi := sub_pos.mpr B.P.eb
  have hw := sub_pos.mpr B.P.bw
  have hi' : B.G.i / (B.G.i - B.G.b) = (B.P.s - B.P.η) / (B.P.b - B.P.η) := by
    rw [← B.i, ← B.difference B.i B.b, mul_div_mul_left _ _ B.rp.ne']
  have hw' : B.G.w / (B.G.b - B.G.w) = (B.P.s - B.P.w) / (B.P.w - B.P.b) := by
    rw [← B.w, ← B.difference B.b B.w, mul_div_mul_left _ _ B.rp.ne']
  have h₁ : B.P.s - B.P.ρ < (B.P.b - B.P.ρ) * ((B.P.s - B.P.η) / (B.P.b - B.P.η)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hi]
    linarith only [mul_pos (sub_pos.mpr B.P.bs) (sub_pos.mpr B.P.re)]
  have h₂ : B.P.s - B.P.f < (B.P.f - B.P.b) * ((B.P.s - B.P.w) / (B.P.w - B.P.b)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hw]
    linarith only [mul_pos (sub_pos.mpr B.P.bs) (sub_pos.mpr B.P.wf)]
  rw [hi', hw', mul_right_comm (B.P.b - B.P.ρ), mul_assoc]
  exact (mul_lt_mul_of_pos_left h₂ (sub_pos.mpr (hr.trans B.P.bs))).trans
    (mul_lt_mul_of_pos_right h₁
      (mul_pos (sub_pos.mpr hf) (div_pos (sub_pos.mpr B.P.ws) hw)))

theorem upper_bound :
    B.F B.P.s < (-B.F B.P.b) * (B.G.i / (B.G.i - B.G.b)) *
      (B.G.w / (B.G.b - B.G.w)) / (1 + B.G.b * B.G.j) := by
  have hg := B.sK.trans (B.P.bk.trans B.P.kg)
  have hd := B.sj.trans_le B.P.jd
  have hj := add_pos zero_lt_one (mul_pos B.G.bp B.G.jp)
  have h₁ : (B.P.γ - B.P.s) * (1 + B.G.b * B.G.j) ≤ B.P.γ - B.P.b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr B.sj)
    rw [mul_left_comm, show (B.P.j - B.P.s) * (1 + B.G.b * B.G.j) = B.P.j - B.P.b from by
      rw [mul_add, mul_one, ← mul_assoc, mul_right_comm, mul_comm _ B.G.j, B.j, B.b];ring]
    linarith only [mul_nonneg (sub_nonneg.mpr B.P.gj) (sub_nonneg.mpr B.P.bs.le)]
  have h₂ := sub_lt_sub_left B.P.bs B.P.δ
  have ht := (sub_pos.mpr (B.P.re.trans B.P.eb))
  have hv := mul_pos (mul_pos (mul_pos ht (sub_pos.mpr (B.P.bw.trans B.P.wf)))
    (div_pos B.G.ip (sub_pos.mpr B.G.bi))) (div_pos B.G.wp (sub_pos.mpr B.G.wb))
  have hu := mul_pos (mul_pos (sub_pos.mpr hg) hj) (sub_pos.mpr hd)
  have hh := mul_le_mul h₁ h₂.le (sub_pos.mpr hd).le (sub_pos.mpr (B.P.bs.trans hg)).le
  rw [lt_div_iff₀ hj]
  unfold F
  linarith only [mul_lt_mul_of_pos_right B.upper_pair hu, mul_le_mul_of_nonneg_left hh hv.le]

end Basis

end
end SPR.N8.Shared44
