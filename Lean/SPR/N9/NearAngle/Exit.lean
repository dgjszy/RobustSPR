import SPR.N9.NearAngle.Interior
import SPR.N9.NearLine.FlatGap

/-!
# Both signs are impossible for a low endpoint in any of the allowed coordinates
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem balance_gap : V.E * (V.h - 1) + V.m * (V.n - V.h) = V.z * (V.h - V.v) := by
  unfold E m z
  ring

theorem share_cost :
    V.shareZ * V.m * (V.q - V.n) * V.z * V.δ / (V.atN V.m * V.E) =
      V.shareZ * V.m * (V.q - V.n) / V.factorY := by
  unfold factorY
  rw [div_div_eq_mul_div,mul_assoc _ V.z V.δ]

theorem Raised.strict {V : View} {s : ℝ} (H : V.Raised s) :
    V.z * (V.width + V.m) * (V.q - 1 + V.m) <
      V.shareRatio * V.E * V.width * (V.q - 1)+
      V.shareZ * V.m * (V.q - V.n) * V.z * V.δ / (V.atN V.m * V.E) := by
  have h₁ := mul_lt_mul_of_pos_left H.from_one V.ep'
  have h₂ : V.m * ((V.n - V.h) * (V.δ - V.v) * (V.q - V.v)) <
      V.m * ((V.h - V.v) * V.shareZ * (V.q - V.n) / V.factorY) := by
    apply mul_lt_mul_of_pos_left _ V.mp
    rw [lt_div_iff₀ V.factor_pos]
    linarith only [H.from_y]
  rw [V.share_cost,show V.width + V.m = V.δ - V.v by unfold width m; ring,
    show V.q - 1 + V.m = V.q - V.v by unfold m; ring]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr V.vh.le)
  rw [← mul_assoc,← mul_assoc,mul_comm (V.h - V.v) V.z,← V.balance_gap]
  unfold width
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂]

/-- Every reference point in the original closed pivot interval has a
strict failure of at least one of the five low - branch inequalities. -/
theorem no_low : ¬ V.Low := by
  intro h
  rcases V.secants h with hf | ⟨s,hs,hp,he⟩
  · exact hf.flat_exit
  have H : V.Raised s := ⟨hs,hp,he⟩
  exact (not_lt_of_ge (V.two_nonneg h)) H.strict

end SPR.N9.FreeRate.View
end
