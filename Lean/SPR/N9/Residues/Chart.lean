import SPR.N9.Residues.Distance

/-!
# The normalized projective chart and its rate multiplier
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def scale := (L.q - L.A) / (L.A - L.a)
def x (t : ℝ) := L.scale * (t - L.a) / (L.q - t)
def speed (t : ℝ) := L.scale * (L.q - L.a) / (L.q - t)^2

theorem aA : L.a < L.A := by linarith only [L.aρ,L.ρη,L.ηb,L.bc,L.cu,L.uξ,L.ξs,L.sA]
theorem Aq : L.A < L.q := by
  have h : L.A < L.δ := L.ok.bands true true false true 1 3 (by decide)
  exact h.trans (L.δy.trans (L.yl.trans (L.lm.trans (L.mn.trans (L.nW₄.trans L.W₄q)))))
theorem aq : L.a < L.q := L.aA.trans L.Aq
theorem scale_pos : 0 < L.scale :=
  div_pos (sub_pos.mpr L.Aq) (sub_pos.mpr L.aA)

theorem speed_pos {t : ℝ} (ht : t < L.q) : 0 < L.speed t :=
  div_pos (mul_pos L.scale_pos (sub_pos.mpr L.aq)) (pow_pos (sub_pos.mpr ht) _)

@[simp] theorem x_a : L.x L.a = 0 := by simp [x]
@[simp] theorem x_A : L.x L.A = 1 := by
  have := sub_pos.mpr L.Aq
  have := sub_pos.mpr L.aA
  unfold x scale
  field_simp

variable {t e : ℝ}

theorem x_diff (ht : t < L.q) (he : e < L.q) :
    L.x e - L.x t = L.scale * (L.q - L.a) * (e - t) / ((L.q - e) * (L.q - t)) := by
  have := sub_pos.mpr ht
  have := sub_pos.mpr he
  unfold x
  field_simp
  ring

theorem x_lt (ht : t < e) (he : e < L.q) : L.x t < L.x e := by
  apply sub_pos.mp
  rw [L.x_diff (ht.trans he) he]
  exact div_pos (mul_pos (mul_pos L.scale_pos (sub_pos.mpr L.aq)) (sub_pos.mpr ht))
    (mul_pos (sub_pos.mpr he) (sub_pos.mpr (ht.trans he)))

theorem x_pos (ht : L.a < e) (he : e < L.q) : 0 < L.x e := by
  simpa only [x_a] using L.x_lt ht he

theorem x_unit (he : e < L.A) : L.x e < 1 := by
  simpa only [x_A] using L.x_lt he L.Aq

theorem rate_eq (ht : t < e) (he : e < L.q) :
    rate t e = rate t L.q + L.speed t * rate (L.x t) (L.x e) := by
  have := sub_pos.mpr he
  have := sub_pos.mpr ht
  have := sub_pos.mpr (ht.trans he)
  have := sub_pos.mpr L.aq
  have := L.scale_pos
  unfold rate speed
  rw [L.x_diff (ht.trans he) he]
  field_simp
  ring

end Row
end
end SPR.N9.Residues
