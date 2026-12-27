import SPR.N9.Budget115.Physical

/-!
# The far factors at the two early double contacts
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def rent (t : ℝ) := (D.d-t)/(D.h-t) * ((D.j-t)/(D.l-t)) *
  ((D.β-t)/(D.γ-t)) * ((D.ν-t)/(D.δ-t))

theorem ab' : D.a < D.b := D.aρ.trans (D.ρη.trans D.ηb)
theorem athe : 0 < D.a := D.αp.trans (D.ατ.trans D.τa)
theorem bh' : D.b < D.h := D.bx.trans (D.xβ.trans D.βh)
theorem bj' : D.b < D.j := D.bh'.trans (D.hm.trans D.mj)
theorem bν' : D.b < D.ν := D.bh'.trans D.hν
theorem bγ' : D.b < D.γ := D.bx.trans D.xγ
theorem bd' : D.b < D.d := D.bc.trans (D.cs.trans D.sd)

private theorem decrease {a b u v : ℝ} (hab : a < b) (hu : b < u) (hv : u < v) :
    0 < (u-b)/(v-b) ∧ (u-b)/(v-b) < (u-a)/(v-a) := by
  have h := hu.trans hv
  refine ⟨div_pos (sub_pos.mpr hu) (sub_pos.mpr h),?_⟩
  rw [div_lt_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr (hab.trans h))]
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hv)]

private theorem add_factor {a b u v : ℝ}
    (h : 0 < b ∧ b < a) (k : 0 < v ∧ v < u) : 0 < b*v ∧ b*v < a*u :=
  ⟨mul_pos h.1 k.1,mul_lt_mul h.2 k.2.le k.1 (h.1.trans h.2).le⟩

theorem rent_falls : 0 < D.rent D.b ∧ D.rent D.b < D.rent D.a := by
  have h₁ := decrease D.ab' D.bd' (D.dx.trans (D.xβ.trans D.βh))
  have h₂ := decrease D.ab' D.bj' (D.jδ.trans D.δl)
  have h₃ := decrease D.ab' (D.bx.trans D.xβ) (D.βk.trans D.kγ)
  have h₄ := decrease D.ab' D.bν' D.νδ
  exact add_factor (add_factor (add_factor h₁ h₂) h₃) h₄

end
end SPR.N9.Twelve.Frame
