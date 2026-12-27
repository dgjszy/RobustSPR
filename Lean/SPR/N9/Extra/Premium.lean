import SPR.N9.Extra.Share
import SPR.N9.Extra.Fee

/-!
# A joint discount for the second Newton fraction
-/
namespace SPR.N9.Extra
noncomputable section

open Polynomial SecPair PairWidth RightPair RightPair.Odd PairBridge PairBridge.Desk RightEven PairJet TwinFee

variable (P : Frame)

def premium := credit P * (z P / P.q + t P / P.V^2)

/-- Only the smaller gain q/V needs checking along with the moving upper gain. -/
structure Second (F τ : ℝ) : Prop where
  lower : value P (P.q/P.V) τ ≤ fee₁ P + premium P
  upper : value P F τ ≤ fee₁ P + premium P

theorem paid {G β x : ℝ} (hg : P.q/P.V ≤ G) (hβ : x * credit P ≤ β) (hx : 0 ≤ x) :
    x * premium P ≤ β*z P/P.q + G*(β/(P.q*P.V))*t P := by
  have hn := mul_nonneg hx (credit_pos P).le
  have hb := hn.trans hβ
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (zn P)) P.qp.le
  have hq := P.qp
  have hv := P.Vp
  have ha : x * credit P / P.V^2 ≤ G*(β/(P.q*P.V)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ β/(P.q*P.V)))
    field_simp
    exact hβ
  apply le_trans _ (add_le_add he (mul_le_mul_of_nonneg_right ha (tn P)))
  unfold premium
  exact le_of_eq (by ring)

theorem use_both {F G β x τ : ℝ} (h : Second P F τ)
    (h₁ : value P 1 τ ≤ fee₀ P) (h₃ : value P F τ ≤ fee₀ P)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hβ : x*credit P ≤ β) (hg : P.q/P.V ≤ G) (hf : G ≤ F) :
    unit P * (value P G (τ + β/(P.q*P.V)) - β*z P/P.q) ≤ P.cost x := by
  have hh := paid P hg hβ hx
  have ho : 1 ≤ G := le_trans ((one_le_div P.Vp).mpr (sub_le_self _ (P.low.trans P.αi).le)) hg
  have ha : value P G τ ≤ fee₀ P := by
    unfold value at *
    rcases le_total 0 (1 - z P - τ * t P) with hm|hm
    · linarith only [h₃,mul_le_mul_of_nonneg_right hf hm]
    linarith only [h₁,mul_le_mul_of_nonpos_right ho hm]
  have hb : value P G τ ≤ fee₁ P + premium P := by
    have h₀ := h.lower
    have h₂ := h.upper
    unfold value at *
    rcases le_total 0 (1 - z P - τ * t P) with hm|hm
    · linarith only [h₂,mul_le_mul_of_nonneg_right hf hm]
    linarith only [h₀,mul_le_mul_of_nonpos_right hg hm]
  rw [← Desk.scale]
  apply mul_le_mul_of_nonneg_left _ (unit_pos P).le
  have he := TwinFee.reduce hx hu ha hb
  unfold value at he ⊢
  linarith only [he,hh]

end
end SPR.N9.Extra
