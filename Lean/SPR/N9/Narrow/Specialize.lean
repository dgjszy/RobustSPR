import SPR.N9.Narrow.Compare
import SPR.N9.Narrow.Certified

/-!
# Specializing the entire closed cube at the true parameters
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


def eligible (s k j : ℕ) :=
  (s = 0 ∧ j = 3 ∧ 1 ≤ k ∧ k ≤ 4) ∨ (s = 1 ∧ j = 1 ∧ 2 ≤ k ∧ k ≤ 6)

def certPrice (s k j g : ℕ) (X : ℝ) :=
  Price.calcPrice (s : ℝ) j k S.B S.V S.p S.n S.e X S.ratio g S.pad

theorem cert {s k j : ℕ} (h : eligible s k j) {X : ℝ} (hx : S.inRange X) :
    0 ≤ S.certPrice s k j (k + j - 2) X := by
  have hb := Price.certified h ⟨S.Bp.le,S.B1.le⟩ ⟨S.Vp.le,S.V1.le⟩
    ⟨S.ratio_pos.le,S.ratio_one.le⟩
    ⟨(div_pos S.np S.pp).le,((div_lt_one S.pp).mpr S.n_p).le⟩
    (h := S.j₀ / 4) ⟨div_nonneg S.jn (by norm_num),by linarith only [S.j4]⟩
    (y := X / S.V) ⟨div_nonneg hx.1 S.Vp.le,(div_le_one S.Vp).mpr hx.2⟩
  have he : S.V * S.ratio = S.p := mul_div_cancel₀ _ S.Vp.ne'
  have hf : 4 * S.n * (S.j₀ / 4) = S.e := by rw [S.e_eq]; ring
  simp only [Price.price,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,he,
    mul_div_cancel₀ _ S.pp.ne',mul_div_cancel₀ _ S.Vp.ne',hf] at hb
  exact hb

theorem clear_ce :
    S.B * S.pad * S.ce₀ = S.pad * S.e - S.δ * (1 - S.B * S.f₀) * S.e * S.scale ^ 3 := by
  rw [ce₀,γ]
  have hb := S.Bp
  have hp := S.pad_pos
  field_simp

theorem clear_due (s : ℕ) :
    3 * S.u₀ s * S.due s =
      3 * s * ((S.p - (1 + S.B) / 2 * S.V) * (1 + S.p) + S.p * S.δ * S.f₀) -
        s * S.A₀ * (1 + S.B) * (1 + S.p) := by
  have hp := S.u₀p s
  rw [due,t₀]
  field_simp

theorem clear_tax : 3 * S.tax = (3 - 2 * S.ratio) * S.A₀ := by rw [tax,β]; ring

theorem clear_q : 2 * (S.p - S.n) = S.modulus * S.q₀ := (mul_div_cancel₀ _ S.mod_pos.ne').symm
theorem clear_f : S.modulus * S.V - S.z * (2 * (S.p - S.n)) = S.modulus * S.f₀ := by
  rw [S.clear_q,f₀]
  ring

theorem clear_mass (s j g : ℕ) (X : ℝ) :
    S.pad * S.u₀ s * S.mass s j g X = S.δ ^ 2 * S.z ^ (g + 1) * S.slack j X :=
  mul_div_cancel₀ _ (mul_pos S.pad_pos (S.u₀p s)).ne'

end Site

end
end SPR.N9.Billing

