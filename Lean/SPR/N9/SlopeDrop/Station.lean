import SPR.N9.RentDrop.Physical
import SPR.N8.Fourth.Contact

/-!
# Reconstructing two rates from the early readings alone

The logarithmic derivative of the actual late product is recovered
at both contacts without any simplicity hypothesis.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open SPR.N8 Fourth Filter Topology

variable (D : Frame)

def earlyRate (t : ℝ) :=
  1 / (D.r - t) + 1 / (D.s - t) + 1 / (D.ρ - t) + 1 / (D.π - t) -
    1 / (0 - t) - 1 / (D.c - t) - 1 / (D.η - t)

def lateRate (t : ℝ) :=
  1 / (D.d - t) - 1 / (D.h - t) + (1 / (D.j - t) - 1 / (D.l - t)) +
    (1 / (D.β - t) - 1 / (D.γ - t)) + (1 / (D.ν - t) - 1 / (D.δ - t))

private theorem line {t p : ℝ} (h : t ≠ p) :
    Rate t (fun x => x - p) (1 / (t - p)) := by
  unfold Rate
  rw [mul_one_div, div_self (sub_ne_zero.mpr h)]
  exact (hasDerivAt_id' t).sub_const p

private theorem sync {t A B : ℝ} {f g : ℝ → ℝ}
    (hf : Rate t f A) (hg : Rate t g B) (hp : f t ≠ 0)
    (hm : IsLocalMin (fun x => f x + g x) t) (he : f t + g t = 0) : A = B := by
  unfold Rate at hf hg
  have h₁ := hm.hasDerivAt_eq_zero (hf.add hg)
  apply mul_left_cancel₀ hp
  linear_combination h₁ - B * he

namespace Live
variable {D} (h : D.Live)
include h

theorem observed {t : ℝ} (ha : D.a ≤ t) (hb : t ≤ D.b)
    (hr : t ≠ D.ρ) (he : t ≠ D.η) (hz : D.P t = 0) :
    D.earlyRate t = D.lateRate t := by
  have ht := D.athe.trans_le ha
  have h₁ := D.ra.trans_le ha
  have h₂ := hb.trans_lt D.bc
  have h₃ := h₂.trans D.cs
  have h₄ := hb.trans_lt D.bh'
  have h₅ := hb.trans_lt (D.bj'.trans (D.jδ.trans D.δl))
  have h₆ := hb.trans_lt D.bγ'
  have h₇ := hb.trans_lt (D.bν'.trans D.νδ)
  have h₈ := h₂.trans D.cπ
  have hp : D.weak t * D.high t ≠ 0 := by
    unfold weak high
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁.ne')
      (sub_ne_zero.mpr h₃.ne)) (sub_ne_zero.mpr h₄.ne)) (sub_ne_zero.mpr h₅.ne))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr)
        (sub_ne_zero.mpr h₈.ne)) (sub_ne_zero.mpr h₆.ne)) (sub_ne_zero.mpr h₇.ne))
  have hm : IsLocalMin (fun x => D.weak x * D.high x + D.p * D.odd x) t := by
    simp_rw [← h.upper]
    filter_upwards [lt_mem_nhds ht] with z hz'
    rw [hz]
    exact mul_nonneg (mul_nonneg (mul_nonneg (D.L.nn hz'.le)
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hi : Rate t (fun x => x) (1 / (t - 0)) := by
    simpa only [sub_zero] using line ht.ne'
  have hf := ((((line h₁.ne').mul (line h₃.ne)).mul (line h₄.ne)).mul (line h₅.ne)).mul
    ((((line hr).mul (line h₈.ne)).mul (line h₆.ne)).mul (line h₇.ne))
  have hg := (Rate.constant D.p).mul ((((((hi.mul (line h₂.ne)).mul
    (line (hb.trans_lt D.bd').ne)).mul (line (hb.trans_lt D.bj').ne)).mul (line he)).mul
      (line (hb.trans_lt (D.bx.trans D.xβ)).ne)).mul (line (hb.trans_lt D.bν').ne))
  have eq := sync hf hg hp hm ((h.upper t).symm.trans hz)
  unfold earlyRate lateRate
  simp only [← neg_sub t,div_neg]
  linarith only [eq]

theorem readings :
    D.earlyRate D.a = D.lateRate D.a ∧ D.earlyRate D.b = D.lateRate D.b :=
  ⟨h.observed le_rfl D.ab'.le D.aρ.ne (D.aρ.trans D.ρη).ne (by simp [P]),
    h.observed D.ab'.le le_rfl (D.ρη.trans D.ηb).ne' D.ηb.ne' (by simp [P])⟩

end Live
end
end SPR.N9.Twelve.Frame
