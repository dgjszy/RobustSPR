import SPR.N9.Chord9.LowCap

/-!
# Joint use of the actual third, fourth and fifth prices

After pairing the two secants, the inverse maximum cancels. The same
inequality holds with either choice of the two low poles.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

private theorem combine {A B C D U W F Y J T Z : ℝ}
    (hp : 0 < D) (hy : 0 < Y) (hc : 0 < C) (hb : 0 < B) (hj : 0 < J)
    (hz : 0 < Z) (hf : 0 < F) (hw : 0 < W) {V : ℝ}
    (h₁ : U * A < D * C) (h₂ : W * B * J < Y * V)
    (h₃ : D * Y * T < U * W * F) (he : A * B = C * Z) :
    T * Z * J < F * V := by
  have h₄ := mul_lt_mul h₁ h₂.le (mul_pos (mul_pos hw hb) hj) (mul_pos hp hc).le
  have h₅ := mul_lt_mul_of_pos_right h₄ hf
  have h₆ := mul_lt_mul_of_pos_right h₃ (mul_pos (mul_pos hc hz) hj)
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos hp hy) hc).le
  linarith only [h₅,h₆,congrArg (fun x : ℝ => U * W * F * J * x) he]

variable (M : Face)

/-- The remaining cost in physical units, for either choice of j. -/
def test (j : ℝ) :=
  ((tracks M).threshold * (u M - j) * (k M - u M)) * (z M - e M) * (l M - j) <
    (u M - R M) * ((E M).γ - u M) * ((h M - j) * (s M - j))

private theorem project {j d : ℝ} (hj : j < P M) (hd : d < P M)
    (hp : (z M - d) * (z M - j) = (z M - c M) * (z M - e M))
    (hq : (u M - d) * (u M - j) = (u M - c M) * (u M - e M))
    (hs : strong M j) : test M j := by
  have h₀ : 0 < u M := tp M 2 (by decide)
  have hz := uz M
  have hl := hz.trans (zl M)
  have hu := hj.trans (Pu M)
  have hg := hz.trans ((E M).ik.trans (E M).kg)
  have ha := compare_low M hd
  have ht := (Middle.both M).2.2.1
  change third M (u M) at ht
  rw [third,left,cost] at ht
  change inverseMax M * (tracks M).threshold *
    (u M * (u M - c M) * (l M - u M) * (u M - e M)) *
    (z M - u M) * (k M - u M) <
    (u M - r M) * (s M - u M) * (h M - u M) *
    (u M - R M) * (u M - P M) * ((E M).γ - u M) at ht
  apply combine (mul_pos (mul_pos (inv_pos M) h₀) (sub_pos.mpr (hd.trans (Pu M))))
    (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hl))
    (sub_pos.mpr ((cP M).trans ((Pu M).trans hz))) (sub_pos.mpr (hu.trans hz))
    (sub_pos.mpr (hu.trans hl)) (sub_pos.mpr (((eP M).trans (Pu M)).trans hz))
    (mul_pos (sub_pos.mpr (Ru M)) (sub_pos.mpr hg))
    (mul_pos (sub_pos.mpr (us M)) (sub_pos.mpr (hl.trans (lh M)))) ha _ _ hp
  · rw [← mul_assoc _ (h M - j)]
    exact hs
  linarith only [ht,congrArg (fun x : ℝ => inverseMax M * u M * (z M - u M) * (l M - u M) *
    (tracks M).threshold * (k M - u M) * x) hq]

theorem constraints : test M (e M) ∧ test M (c M) := by
  exact ⟨project M (eP M) (cP M) rfl rfl (strengthen M).1,
    project M (cP M) (eP M) (mul_comm _ _) (mul_comm _ _) (strengthen M).2⟩

end SPR.N9.Chord9.Free
end
