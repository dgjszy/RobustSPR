import SPR.N5.FixedFourth.Quotients
import SPR.N5.FixedFourth.Compensation

/-!
# The physical lower - lower corner

On p ≤ t ≤ 1 the lower even edge can be negative. The lower
odd edge in the original units pays for the whole negative term.
This proof does not replace the fourth corner by the sheared one.
-/

namespace SPR.N5.FixedFourth.Band

noncomputable section

variable (K : Band) {t : ℝ}

def oddLine (t : ℝ) := K.m + K.J * K.x - (K.j + K.J) * t

private theorem adjust (ht : t ≤ 1) :
    K.X + K.τ * (K.J * K.u - K.L * K.d * K.u) ≤ K.τ * K.oddLine t := by
  have h₁ := K.matched
  have h₂ := mul_nonneg (mul_pos K.wt K.base).le (sub_nonneg.mpr ht)
  unfold X oddLine
  unfold δ at h₁
  unfold u at h₁ ⊢
  linarith only [h₁, h₂]

theorem odd_pos (ht : t ≤ 1) : 0 < K.oddLine t := by
  have h₁ : 0 ≤ K.J * K.u - K.L * K.d * K.u := by
    linarith only [K.d_fourth, mul_nonneg K.hd (sq_nonneg K.z)]
  exact pos_of_mul_pos_right ((add_pos_of_pos_of_nonneg K.X_pos
    (mul_nonneg K.wt.le h₁)).trans_le (K.adjust ht)) K.wt.le

private theorem compare (ht : t ≤ 1) :
    K.τ * (K.x - t) ≤ K.h - t := by
  have h₁ := mul_nonneg (show 0 ≤ 1 - K.τ by linarith only [K.half]) (sub_nonneg.mpr ht)
  unfold h u
  linarith only [h₁]

private theorem pay_odd (ht : t ≤ 1) :
    (K.X + K.τ * (K.J * K.u - K.L * K.d * K.u)) * (K.x - t) ≤ (K.h - t) * K.oddLine t := by
  linarith only [mul_le_mul_of_nonneg_right (K.adjust ht) (sub_nonneg.mpr (ht.trans K.hx.le)),
    mul_le_mul_of_nonneg_right (K.compare ht) (K.odd_pos ht).le]

private theorem draw (hp : K.p ≤ t) (ht : t ≤ 1) :
    K.R₀ * ((t - K.p) * (K.z - t)) ≤ t * K.X := by
  have hu := K.hp.trans_le hp
  have h₁ : (t - K.p) * (K.z - t) ≤ t * K.w * (K.z - K.p) := by
    apply mul_le_mul
    · unfold w
      linarith only [mul_le_mul_of_nonneg_left ht K.hp.le]
    · linarith only [hp]
    · exact sub_nonneg.mpr (ht.trans (K.hx.trans K.xz).le)
    · exact mul_nonneg hu.le K.hw.le
  linarith only [mul_le_mul_of_nonneg_left h₁ K.R₀_pos.le,
    mul_le_mul_of_nonneg_left K.reserve hu.le]

theorem P_eq (t : ℝ) :
    K.P t = (K.R₀ * (1 - t) + K.δ * (1 + (1 - t) / K.L)) * (K.x - t) - t * (K.X + (1 - t)) := by
  unfold P R δ X
  have hl := K.hl
  field_simp
  unfold L v
  ring

set_option maxHeartbeats 600000 in
-- The physical identity combines four inequalities before collecting terms.
/-- The only remaining physical corner in the first band. -/
theorem bottomCorner (hp : K.p ≤ t) (ht : t ≤ 1) :
    0 ≤ K.P t * K.F t + t * (K.h - t) * (K.O t - K.J * K.F t) := by
  have hn := (K.hp.trans_le hp).le
  have hx := sub_nonneg.mpr (ht.trans K.hx.le)
  have hy := sub_nonneg.mpr ht
  have hz := sub_nonneg.mpr (ht.trans (K.hx.trans K.xz).le)
  have hu := mul_nonneg (sub_nonneg.mpr hp) hz
  have h₁ := mul_le_mul_of_nonneg_right (K.draw hp ht) (mul_nonneg hy hx)
  have h₂ := mul_le_mul_of_nonneg_right (K.cost hp ht) hx
  have h₃ := mul_le_mul_of_nonneg_right (K.pay_odd ht) (mul_nonneg hn hy)
  have h₄ := mul_le_mul_of_nonneg_right (K.compare ht)
    (mul_nonneg hn (mul_nonneg K.gain hu))
  have h₅ := mul_nonneg (mul_nonneg hn (add_nonneg K.X_pos.le hy)) hu
  rw [K.P_eq]
  unfold F O
  unfold oddLine at h₃
  linarith only [h₁, h₂, h₃, h₄, h₅]

end
end SPR.N5.FixedFourth.Band
