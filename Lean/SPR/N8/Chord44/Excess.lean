import SPR.N8.Chord44.Pairing
import SPR.N8.Chord44.Physical

/-!
# The forward 01144 chord has positive separation

Both inner roots pay for the same change of width. No reciprocal
factor is used for the physical cubic in this orientation.
-/

namespace SPR.N8.Chord44

open Polynomial

noncomputable section

namespace Expanded

variable (P : Expanded)

/-- The price at the inner pair leaves less than one excess interval. -/
private theorem inner :
    (1 - P.I) * (1 - P.K) < (1 - P.X) * ((1 - P.Y) + P.Y * (P.p - P.D) / P.p) := by
  have h : (P.X-P.I)+(P.Y-P.K) < P.Y*(P.p-P.D)/P.p := by
    rw [lt_div_iff₀ P.pp]
    apply lt_of_mul_lt_mul_left _ P.Xp.le
    have hk := mul_pos (sub_pos.mpr P.IX) (sub_pos.mpr P.XK)
    linarith only [P.Dxy,P.FK,mul_pos hk P.pp]
  linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr P.X1),
    mul_pos (sub_pos.mpr P.IX) (sub_pos.mpr P.XK)]

private theorem combine :
    (P.p - 1) * ((1 - P.X) * ((1 - P.Y) + P.Y * (P.p - P.D) / P.p)) =
      (1 - P.X) * (1 - P.Y) * (P.D - 1) + (1 - P.X) * (P.p - P.D) * (1 - P.Y / P.p) := by
  have hp := P.pp
  field_simp
  ring

private theorem excess_ge (h : P.switched = false) :
    (1 - P.X) * (P.p - P.D) * (1 - P.Y / P.p) ≤ P.excess := by
  have hx : 2-P.Y < P.p := by
    apply lt_of_mul_lt_mul_left _ P.pp.le
    linarith only [P.pX,sq_nonneg (P.p-1),mul_lt_mul_of_pos_left
      (P.XK.trans P.KY) P.pp]
  have h₀ : 1-P.Y/P.p ≤ 2*(1-P.invA*P.W/P.p) := by
    rw [Layout.invA,P.A_eq,div_one,one_mul]
    have hp := P.pp
    field_simp
    linarith only [hx,P.W1]
  have h₁ : 1-P.X ≤ 1-P.σ :=
    sub_le_sub_left ((P.σX h).trans (mul_le_of_le_one_left P.Xp.le P.θ1)) 1
  have h₂ := (div_lt_one P.pp).mpr (P.Y1.trans P.p1)
  have h₃ := mul_le_mul h₀ h₁ (sub_nonneg.mpr P.X1.le) ((sub_nonneg.mpr h₂.le).trans h₀)
  unfold excess
  linarith only [mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr P.D_lt.le)]

/-- The chord has to rise in the forward coordinates. -/
theorem no_same (h : P.switched = false) : False := by
  obtain ⟨F⟩ := P.sheets
  have hc := P.cost_lt
  rw [Layout.invA,P.A_eq,div_one,mul_assoc] at hc
  have hp := hc.trans (mul_lt_mul_of_pos_left P.inner (sub_pos.mpr P.p1))
  rw [P.combine] at hp
  have hb := P.balance
  rw [P.decompose] at hb
  linarith only [hp,hb,P.initial_pos,P.defect_le F h,P.residual_ge,P.excess_ge h]

end Expanded

/-- Separation in the original frequency square variable, before rescaling. -/
theorem separation {K : General.Box 8} {W : Witness K}
    {t a b x y : Fin W.chart.rows} (R : W.Regular)
    (h : Pattern W.chart W.left W.right false t a b x y) :
    W.atNode false a + W.atNode false b < R.root false 0 + R.root false 2 := by
  let V := placement W R h
  change V.a + V.b < V.r + V.s
  by_contra! ho
  have hr : (V.b-V.r)*(V.s-V.b) ≤ (V.a-V.r)*(V.s-V.a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr V.ab.le) (sub_nonneg.mpr ho)]
  obtain ⟨P,hP⟩ := physical W h hr
  obtain ⟨Q,hQ⟩ := P.expand
  subst P
  apply Q.no_same
  exact congrArg Back.Layout.switched hP

end
end SPR.N8.Chord44
