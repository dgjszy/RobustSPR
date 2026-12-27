import SPR.N9.RightEven.Ledger

/-!
# The same weight without fixing the scale
-/
namespace SPR.N9.Extra
noncomputable section

open RightEven PairJet

variable {h L V I P A β Θ z d : ℝ}

def raw (d h L V : ℝ) := h * L * V / ((d + L) * V + h * L)

/-- The same β occurs on both axes. The sign of the Θ term matters. -/
theorem spread (ha₀ : 0 < d) (hh : 0 < h) (hl : 0 < L) (ht : h ≤ L) (hv : L ≤ V)
    (hi : 0 ≤ I) (hp : 1 ≤ P) (hw : 0 ≤ Θ) (hz : 0 ≤ z)
    (he : V * P = V + β + Θ / (V + I))
    (ha : A = h * L - β * (d + L) + Θ)
    (hc : (1 - z) * (h * L * P) = A) :
    z * raw d h L V ≤ β := by
  have vp := hl.trans_le hv
  have hd : h * L ≤ V * (V + I) := by
    have hb : h ≤ V := ht.trans hv
    exact mul_le_mul hb (by linarith) hl.le vp.le
  have hx := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ Θ / (V + I))
  have heq : Θ * V = V * (V + I) * (Θ / (V + I)) := by field_simp
  rw [raw,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he₁ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ z * h * L * V by positivity)
  linarith only [he₁,hx,heq,congrArg (· * V) hc,congrArg (· * V) ha,
    congrArg (· * (h * L)) he]

def credit (P : Frame) := raw P.d P.h P.L P.V

theorem credit_pos (P : Frame) : 0 < credit P :=
  div_pos (mul_pos (mul_pos P.hp P.Lp) P.Vp)
    (add_pos (mul_pos (add_pos P.dp P.Lp) P.Vp) (mul_pos P.hp P.Lp))

section
variable {P : Frame} {ρ π : ℝ} {L : Rates} (H : Frame.Readings P ρ π L)
include H

theorem portion (hr : P.α < ρ) (ht : P.α < π) (hc : L.c ≤ P.α * L.b)
    :
    P.weight L (P.evalP ρ π) * credit P ≤ P.beta ρ π := by
  have hB := H.balance hr ht hc
  have hl : P.h ≤ P.L := by
    unfold Frame.h Frame.L
    linarith only [P.gp,P.pN,P.Nδ]
  have hv : P.L ≤ P.V := by
    unfold Frame.L Frame.V
    linarith only [P.iY,P.δq]
  have hf := H.first
  rw [mul_comm _ (P.beta ρ π),add_comm P.L] at hf
  exact spread P.dp P.hp P.Lp hl hv P.Ip.le (H.above hr ht).le
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr ht)).le hB.weight_nonneg
    (P.relative ρ π) hf hB.split

end

end
end SPR.N9.Extra
