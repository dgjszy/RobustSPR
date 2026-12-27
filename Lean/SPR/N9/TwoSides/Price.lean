import SPR.N9.TwoSides.Split

/-!
# Uncancelled upper comparison and its falling factor

For the full interval [a,b] the term with the upper gain is bounded
by the same quadratic multiple of the early ratio. The sign can be
read without dividing by t - ρ, even at the two interposed roots.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open SPR.N8

variable (D : Frame)

def payAt (o t : ℝ) := D.p * (t / (t - o)) * D.rent t

def reading (o t : ℝ) := (t - D.ρ) * D.shortFrom o t

private theorem ratio_step {a b u v : ℝ} (hab : a < b) (hu : b < u) (hv : u < v) :
    0 < (u - b) / (v - b) ∧ (u - b) / (v - b) < (u - a) / (v - a) := by
  have h := hu.trans hv
  refine ⟨div_pos (sub_pos.mpr hu) (sub_pos.mpr h),?_⟩
  rw [div_lt_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr (hab.trans h))]
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hv)]

private theorem product_step {a b c d : ℝ}
    (ha : 0 < a ∧ a < b) (hb : 0 < c ∧ c < d) : 0 < a * c ∧ a * c < b * d :=
  ⟨mul_pos ha.1 hb.1,mul_lt_mul ha.2 hb.2.le hb.1 (ha.1.trans ha.2).le⟩

theorem price_falls {o u v : ℝ} (hp : 0 ≤ o) (ho : o < u) (hu : u < v) (hv : v ≤ D.b) :
    D.payAt o v < D.payAt o u := by
  have h₁ := ratio_step hu (hv.trans_lt D.bd') (D.dx.trans (D.xβ.trans D.βh))
  have h₂ := ratio_step hu (hv.trans_lt D.bj') (D.jδ.trans D.δl)
  have h₃ := ratio_step hu (hv.trans_lt (D.bx.trans D.xβ)) (D.βk.trans D.kγ)
  have h₄ := ratio_step hu (hv.trans_lt D.bν') D.νδ
  have hr := product_step (product_step (product_step h₁ h₂) h₃) h₄
  have hs : v / (v - o) ≤ u / (u - o) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (ho.trans hu)) (sub_pos.mpr ho)]
    linarith only [mul_nonneg hp (sub_pos.mpr hu).le]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_left hs D.pp.le) hr.2 hr.1.le
    (mul_pos D.pp (div_pos (hp.trans_lt ho) (sub_pos.mpr ho)))

namespace Live
variable {D} (h : D.Live)
include h

theorem paid_at {o t : ℝ} (hp : 0 ≤ o) (ho : o < t) (hb : t ≤ D.b) :
    (t - D.η) * D.payAt o t ≤ D.reading o t := by
  have h₁ := sub_pos.mpr (hb.trans_lt D.bc)
  have h₂ := sub_pos.mpr (hb.trans_lt D.bh')
  have h₃ := sub_pos.mpr (hb.trans_lt (D.bj'.trans (D.jδ.trans D.δl)))
  have h₄ := sub_pos.mpr (hb.trans_lt D.bγ')
  have h₅ := sub_pos.mpr (hb.trans_lt (D.bν'.trans D.νδ))
  have h₆ := sub_pos.mpr ho
  have hz : 0 ≤ D.P t := mul_nonneg (mul_nonneg (mul_nonneg
    (D.L.nn (hp.trans ho.le)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  rw [h.upper] at hz
  unfold weak high odd at hz
  unfold reading payAt rent shortFrom
  field_simp
  linear_combination hz

theorem paid_eq {o t : ℝ} (ht : 0 < t) (hb : t ≤ D.b) (hr : t ≠ D.ρ)
    (hz : D.P t = 0) :
    D.reading o t = (t - D.η) * D.payAt o t := by
  rw [reading, D.short_rescale ht, h.short_eq ht hb hr hz, payAt]
  have hn := sub_ne_zero.mpr hr
  rw [show (t - D.ρ) * (t / (t - o) * (D.p * D.rent t * ((t - D.η) / (t - D.ρ)))) =
    (t - D.η) * (D.p * (t / (t - o)) * D.rent t) * ((t - D.ρ) / (t - D.ρ)) by ring,
    div_self hn, mul_one]
end Live
end
end SPR.N9.Twelve.Frame
