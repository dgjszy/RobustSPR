import SPR.N9.SplitGain.Read

/-!
# The two independent ordinary widths at the first reading
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


theorem an : L.a < L.n := L.au.trans (L.uv.trans (L.vh.trans (L.hN.trans L.Nn)))
theorem ak : L.a < L.k := L.af.trans L.fk
theorem aA : L.a < L.A := L.au.trans (L.ui.trans L.iA)
theorem aN : L.a < L.N := L.au.trans (L.uv.trans (L.vh.trans L.hN))
theorem aW₄ : L.a < L.W₄ := L.an.trans L.nW₄
theorem ad : L.a < L.d := L.au.trans (L.uv.trans L.vd)

def Λ (t : ℝ) := L.μ * (L.γ - t) * (L.δ - t) / (L.κ * (L.k - t) * (L.n - t))

theorem Λ_pos {t : ℝ} (ht : t < L.k) : 0 < L.Λ t := by
  have ht' := ht.trans (L.kh.trans (L.hN.trans L.Nδ))
  exact div_pos (mul_pos (mul_pos L.μp (sub_pos.mpr (ht.trans L.kγ))) (sub_pos.mpr ht'))
    (mul_pos (mul_pos L.κp (sub_pos.mpr ht)) (sub_pos.mpr (ht'.trans L.δn)))

private theorem corner {a b c d k n κ x : ℝ}
    (hp : 0 < κ) (hac : a < c) (hbc : b < c) (hcd : c < d) (hck : c < k) (hcn : c < n)
    (hx : x - κ * ((a - b) * (a - d) * (k - a) * (n - a)) ≤
      0 - κ * ((c - b) * (c - d) * (k - c) * (n - c))) :
    x < (κ * (k - a) * (n - a)) * (c - a) * (d - a) := by
  let T := fun y ↦ κ * (k - y) * (n - y)
  have h₁ : T c < T a := mul_lt_mul
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hac k) hp) (sub_lt_sub_left hac n).le
    (sub_pos.mpr hcn) (mul_pos hp (sub_pos.mpr (hac.trans hck))).le
  have h₂ : 0 < T a := mul_pos (mul_pos hp (sub_pos.mpr (hac.trans hck)))
    (sub_pos.mpr (hac.trans hcn))
  have hr : x ≤ T c * (c - b) * (d - c) - T a * (a - b) * (d - a) := by
    unfold T
    linarith only [hx]
  apply hr.trans_lt
  change _ < T a * (c - a) * (d - a)
  have hm : T c * (c - b) * (d - c) < T a * (c - b) * (d - a) := mul_lt_mul
    (mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hbc)) (sub_lt_sub_left hac d).le
    (sub_pos.mpr hcd) (mul_pos h₂ (sub_pos.mpr hbc)).le
  linarith only [hm]

theorem first_even :
    L.F₁.eval L.a < (L.κ * (L.k - L.a) * (L.n - L.a)) * (L.ρ - L.a) * (L.i - L.a) := by
  have he := L.ok.width_mono false L.ap L.aρ.le
  rw [Data.W,eval_sub,eval_sub,L.ok.root false true 0,L.readF,L.readF] at he
  exact corner L.κp L.aρ L.αρ (L.ρπ.trans L.πi) (L.ρu.trans (L.uv.trans L.vk))
    (L.ρu.trans (L.uv.trans (L.vh.trans (L.hN.trans L.Nn)))) he

theorem lambda_cap : L.Λ L.a * (L.π - L.a) < L.v - L.a := by
  have he := L.first_even
  rw [L.readF₁,← neg_sub L.ρ,← neg_sub L.π,neg_mul_neg] at he
  refine lt_trans ?_ (sub_lt_sub_right L.iv L.a)
  rw [Λ,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos (mul_pos L.κp (sub_pos.mpr L.ak))
    (sub_pos.mpr L.an))]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.aρ).le
  convert he using 1 <;> ac_rfl

theorem first_odd :
    L.θ * (L.N - L.a) * (L.W₄ - L.a) * (L.η - L.a) * (L.A - L.a) < L.H.eval L.a := by
  have he := L.ok.width_mono true L.ap L.aη.le
  rw [Data.W,eval_sub,eval_sub,L.ok.root true false 0,L.readH₁,L.readH₁] at he
  have h₁ := L.ηξ.trans (L.ξu.trans (L.ui.trans L.iA))
  have h₂ := L.ηv.trans (L.vh.trans L.hN)
  have h₃ := h₂.trans (L.Nn.trans L.nW₄)
  let T := fun t ↦ L.θ * (L.A - t) * (L.N - t) * (L.W₄ - t)
  have hm : T L.η < T L.a := by
    have hp := L.θp
    have ha := L.aη
    unfold T
    gcongr
  have ht := mul_lt_mul_of_pos_right hm (sub_pos.mpr L.ηξ)
  unfold T at ht
  linarith only [ht,he]

end Frame

end
end SPR.N9.SplitGain

