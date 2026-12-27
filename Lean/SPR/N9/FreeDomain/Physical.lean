import SPR.N9.FreeDomain.Shape

/-!
# One and the same first-root tier pays for Ω, the bid and the intercept
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain

private theorem top_parameter {s : Tier} (h : Stage V.τ V.m s) :
    ∃ o ∈ Set.Ico (0:ℝ) 1,
      (V.width + 1) * (s.real V.m).v + V.z * ((s.real V.m).v + (s.real V.m).r * V.width) * o =
        (s.real V.m).v * V.Ω := by
  let c := s.real V.m
  have hv : 0 < c.v := h.tv
  have hr : 0 < c.r := h.rv
  have h₁ : 1 / (1 + extra V.τ 1) ≤ c.r / c.v := h.ratio V.τp
  have h₂ : V.Ω < V.δ + V.z * (1 + V.width * (c.r / c.v)) := by
    have h₀ := mul_le_mul_of_nonneg_left h₁ V.width_pos.le
    rw [← mul_div_assoc, mul_one] at h₀
    exact V.Ω_limit.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h₀) V.z_pos.le))
  have hd := mul_pos V.z_pos (add_pos hv (mul_pos hr V.width_pos))
  refine ⟨c.v * (V.Ω - V.δ) / (V.z * (c.v + c.r * V.width)),⟨div_nonneg
    (mul_pos hv (sub_pos.mpr V.δΩ)).le hd.le,?_⟩,?_⟩
  · rw [div_lt_one hd]
    field_simp at h₂
    linarith only [h₂]
  · change (V.width + 1) * c.v + V.z * (c.v + c.r * V.width)*_ = c.v * V.Ω
    rw [mul_div_cancel₀ _ hd.ne',width,sub_add_cancel]
    ring

def time (s : Tier) := (s.real V.m).k / (V.n * (s.real V.m).k + (s.real V.m).j)

theorem table {s : Tier} {q : Zone} (h : Stage V.τ V.m s)
    (hb : Band V.width V.a q) :
    let T := (s.real V.m).T
    Bound q V.width V.b V.m V.a V.z V.n V.E (V.price q T) (V.discountY T)
      (V.intensity T) (V.time s) := by
  obtain ⟨p,rfl,hp,hd⟩ := h.pages.locate V.ap V.a1 hb
  obtain ⟨o,ho,he⟩ := V.top_parameter h
  have w := hp.sound hd ⟨V.bp.le,V.b1⟩ ⟨V.mp.le,V.m1⟩ ho
  have hj := add_pos_of_nonneg_of_pos (mul_nonneg V.n_pos.le h.kn) h.jp
  apply real_bound p.zone (s.real V.m) V.bz (by unfold z; ring) (V.oneK.trans V.kn)
    V.mp (V.mp.le.trans h.low) h.tv hj V.Ωp he (ζ := V.ζ) _ rfl rfl _ rfl w
  · rw [width,sub_add_cancel,ζ]
  · exact (mul_div_cancel₀ _ hj.ne').symm


end SPR.N9.FreeRate.View
end
