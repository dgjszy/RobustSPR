import SPR.N8.Data33.Widths

/-!
# Positive losses and two bounds from the odd width
-/

namespace SPR.N8.Data33

noncomputable section

open Polynomial General General.RadiusBound Five


namespace Frame

def shift (B : Frame) := B.ξ-B.η
def jump (B : Frame) := B.k-B.A-B.shift
def θ (B : Frame) := B.G/B.g

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem shift_pos : 0 < B.shift := sub_pos.mpr H.ex
theorem θpos : 0 < B.θ := div_pos H.Gp H.gp
theorem θone : B.θ ≤ 1 := (div_le_one H.gp).mpr H.oddCoeffs.1

theorem jump_cost : B.shift * (B.k-B.ξ) ≤ B.jump * (B.n-B.A) := by
  have ha := H.ξi.trans H.iA
  have hh := H.odd.mono H.ξp.le ha.le
  simp only [Frame.D,Frame.plus,Frame.minus,sub_self,mul_zero,zero_mul,zero_sub] at hh
  apply le_of_mul_le_mul_left _ (mul_pos H.gp (sub_pos.mpr ha))
  unfold Frame.jump Frame.shift
  linarith only [hh]

theorem jump_pos : 0 < B.jump :=
  pos_of_mul_pos_left ((mul_pos H.shift_pos (sub_pos.mpr (H.ξi.trans H.ik))).trans_le
    H.jump_cost) (sub_pos.mpr H.An).le

theorem ik_shift : B.i+B.shift < B.k := by
  have h := H.jump_pos
  unfold Frame.jump at h
  linarith only [H.iA,h]

theorem payment {w : ℝ} (hw : 0 ≤ w) :
    B.n-w+B.jump ≤ B.θ * (B.N-w) := by
  have hs := add_nonneg (add_nonneg hw H.ξp.le) H.Ap.le
  have h := mul_nonneg (sub_nonneg.mpr H.oddCoeffs.1) hs
  rw [Frame.θ,div_mul_eq_mul_div,le_div_iff₀ H.gp]
  unfold Frame.jump Frame.shift
  linarith only [h,H.oddCoeffs.2]

theorem N_lower : B.n+B.jump ≤ B.N := by
  have h := H.payment (w := 0) le_rfl
  simp only [sub_zero] at h
  exact h.trans (mul_le_of_le_one_left H.Np.le H.θone)

/-- Exact price from the lower odd root at ξ and a possibly zero early reading. -/
theorem pay_early {t : ℝ} (ht : 0 ≤ t) (he : t < B.ξ) :
    B.θ * ((B.A-t)*(B.N-t)) ≤
      (B.k-t)*(B.n-t) - B.shift * (B.k-B.ξ+B.n-t) := by
  have h := H.odd.mono ht he.le
  simp only [Frame.D,Frame.plus,Frame.minus,sub_self,mul_zero,zero_mul,zero_sub] at h
  rw [Frame.θ,div_mul_eq_mul_div,div_le_iff₀ H.gp]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  unfold Frame.shift
  linarith only [h]

end Valid

end
end SPR.N8.Data33
