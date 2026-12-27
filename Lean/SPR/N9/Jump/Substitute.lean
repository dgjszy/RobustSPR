import SPR.N9.LowJet.Low
import SPR.N9.Jump.Certified

/-!
# A lower price that retains both large p slopes
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

def τ := P.η * ((P.p + P.b) / (P.p + P.L)) * P.T₁
def ν := P.lam * (1 + P.p) / P.T₁
def Z₁ := P.p * (P.τ - P.L) / (P.p + P.τ)
def C₁ := P.p + P.ν * (P.Z₁ + P.L)
def firstZ (e : ℝ) := P.p * (P.p - e) / (2 * P.p + P.b)

theorem ν1 : P.ν < 1 := by
  rw [ν,div_lt_one P.T₁p]
  exact lt_of_mul_lt_mul_right (by rw [mul_comm P.T₁]; exact P.cost_one) P.Γp.le

theorem νp : 0 < P.ν := div_pos (mul_pos P.lp (add_pos one_pos P.pp)) P.T₁p

theorem smallΓ : (P.p + P.b) / (P.p + P.L) ≤ P.Γ := by
  rw [Γ,div_le_div_iff₀ (add_pos P.pp P.Lp)
    (add_pos_of_pos_of_nonneg (add_pos P.pp P.hp) P.ell0),L]
  linarith only [mul_nonneg P.ell0 (sub_pos.mpr P.bh).le]

theorem tau_lower : P.p + P.b < P.τ := by
  have he : P.p + P.L < P.T₁ := lt_add_of_pos_right _ (mul_pos P.lp (sub_pos.mpr P.L1))
  rw [τ,mul_assoc]
  have ha := div_pos (add_pos P.pp P.bp) (add_pos P.pp P.Lp)
  apply lt_trans _ (lt_mul_of_one_lt_left (mul_pos ha P.T₁p) P.η1)
  simpa only [div_mul_cancel₀ _ (add_pos P.pp P.Lp).ne'] using
    mul_lt_mul_of_pos_left he ha

theorem tau_pos : 0 < P.τ := (add_pos P.pp P.bp).trans P.tau_lower
theorem tau_upper : P.τ ≤ P.η * P.T := by
  rw [τ,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right P.smallΓ P.T₁p.le).trans (le_max_right _ _)) P.ηp.le

theorem z₁_lower : P.firstZ P.ell < P.Z₁ := by
  rw [firstZ,Z₁,div_lt_div_iff₀ (add_pos (by have := P.pp; positivity) P.bp)
    (add_pos P.pp P.tau_pos)]
  have he := mul_pos (mul_pos P.pp (add_pos P.pp P.Lp)) (sub_pos.mpr P.tau_lower)
  unfold L at *
  linarith only [he]

theorem z₁_upper : P.Z₁ ≤ P.lowZ := by
  rw [Z₁,lowZ,div_le_div_iff₀ (add_pos P.pp P.tau_pos) (add_pos P.pp (mul_pos P.ηp P.Tp))]
  linarith only [mul_nonneg (mul_pos P.pp (add_pos P.pp P.Lp)).le (sub_nonneg.mpr P.tau_upper)]

theorem firstZ_pos (hp : 3 / 2 ≤ P.p) {e : ℝ} (he : e ≤ 1) : 0 < P.firstZ e := by
  have h := P.pp
  have hb := P.bp
  exact div_pos (mul_pos P.pp (by linarith only [hp,he])) (by positivity)

theorem z₁_pos (hp : 3 / 2 ≤ P.p) : 0 < P.Z₁ :=
  (P.firstZ_pos hp (show P.ell ≤ 1 by linarith only [P.ell_lt,P.hp])).trans P.z₁_lower

theorem c₁_gt (hp : 3 / 2 ≤ P.p) : P.p < P.C₁ :=
  lt_add_of_pos_right _ (mul_pos P.νp (add_pos (P.z₁_pos hp) P.Lp))

theorem Tests.big_gap {P : Data} (g : P.Tests) : P.Gap P.Z₁ P.C₁ := by
  apply P.line_gap (P.z₁_upper.trans (show P.lowZ ≤ P.z from g.z_lower.le)) P.ν1.le
  rw [C₁,add_assoc,← mul_add,show P.Z₁ + P.L + (P.z - P.Z₁) = P.z + P.L by ring]
  rw [← sub_le_iff_le_add']
  exact g.bridge_high.le.trans (mul_le_mul_of_nonneg_right
    ((lt_div_iff₀ P.T₁p).mpr P.V₁).le (add_pos P.zp P.Lp).le)
end
end SPR.N9.Plane.Data
