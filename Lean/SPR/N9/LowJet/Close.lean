import SPR.N9.LowJet.Read
import SPR.N9.LowJet.All
import SPR.N9.Plane.Secant

/-!
# The small p contradiction with two closed half-thresholds
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

namespace Tests
variable {P} (g : P.Tests)
include g

theorem U_scale : (1 - P.h) * (1 - P.ρ ^ 2) + (1 - P.b) * (1 - P.t) * P.ρ ^ 2 =
    P.U₀ * (1 - P.ρ ^ 2) := by
  rw [U₀,add_mul,div_mul_cancel₀ _ (sub_pos.mpr (g.rho_k.trans P.k1)).ne']

theorem form_eq (h : P.h ≤ 1 / 2) (n : ℕ) (e d : ℝ) :
    form n P.h (P.b / P.h) (P.t / P.h) P.ρ e d =
    combine n P.h P.b P.t P.ρ (P.mass * P.Z₀) P.mass
      (P.mass * P.E₀) (2 * P.mass * P.D₀) e d := by
  have hl : 1 - 2 * P.h + P.b + P.b * P.t * P.ρ ^ 2 = P.L := by
    rw [L,P.ell_eq h]
    ring
  have hy : P.t / P.h * P.ρ ^ 2 = P.Y := by rw [P.gain_eq,div_mul_eq_mul_div]
  norm_num only [form,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,
    div_mul_cancel₀ _ P.hp.ne',g.U_scale,hl]
  have hz : 6 * (P.U₀ * (1 - P.ρ ^ 2) - P.L * (1 - P.ρ ^ 2)) -
      5 * (P.U₀ * (1 - P.ρ ^ 2)) * (P.t / P.h) * P.ρ ^ 2 = P.mass * P.Z₀ := by
    rw [mul_assoc _ (P.t / P.h),hy,Z₀,mass,ξ]
    ring
  rw [hz,mul_assoc _ (P.t / P.h),hy,mul_assoc _ (P.t / P.h),hy]
  congr 1
  · rw [E₀,mass,ξ]; ring
  · rw [D₀,mass,ξ]; ring

/-- Equation (1661) excludes every small p layout, also at either dividing surface. -/
theorem large_p (h : P.h ≤ 1 / 2) : 3 / 2 < P.p := by
  by_contra! hp
  have hh : Unit (2 * P.h) := ⟨by linarith only [P.hp],by linarith only [h]⟩
  have hl : Unit (P.b / P.h) :=
    ⟨(div_pos P.bp P.hp).le,(div_le_one P.hp).mpr P.bh.le⟩
  have hw : Unit (P.t / P.h) :=
    ⟨(div_pos P.tp P.hp).le,(div_le_one P.hp).mpr P.th.le⟩
  obtain ⟨n,e,d,hn,he,hd,hs⟩ := LowJet.support hh hl hw ⟨P.rhop.le,g.rho1.le⟩
  rw [g.form_eq h] at hs
  exact (g.negative (g.three h hp) hn he hd).not_ge hs
end Tests
end
end SPR.N9.Plane.Data
