import SPR.N8.Third.Weights

/-!
# The genuine third odd root pays the interpolation price

All identities concern the same odd product and the two true even ends.
The interpolation quotient has alternating signs at the four early
contacts. At the third odd root this makes the quadratic interpolant
strictly negative, including when the initial root order is only closed.
-/

namespace SPR.N8.Third

open Polynomial

noncomputable section

/-- Remaining affine factor times the last square, without fixing its scale. -/
def tail (m d w t : ℝ) := (m*t+d)*(w-t)^2

/-- Two polynomial identities after removing the origin factor. -/
structure Readings (Y F E H : ℝ[X]) (a b u v p q r w m d : ℝ) : Prop where
  degree : Y.natDegree ≤ 6
  lower : ∀ t, Y.eval t - triple p q r t * F.eval t =
    tail m d w t * ((t-u)*(t-v))^2
  upper : ∀ t, Y.eval t - triple p q r t * (F.eval t + E.eval t) =
    H.eval t * ((t-a)*(t-b))^2
  hdeg : H.natDegree ≤ 3
  htop : 0 ≤ H.coeff 3
  nonneg : ∀ t, 0 < t → 0 ≤ H.eval t
  leading : 0 < m
  constant : 0 ≤ d

variable {Y F E H : ℝ[X]} {a b u v p q r w m d z : ℝ}

theorem tail_pos {t : ℝ} (hm : 0 < m) (hd : 0 ≤ d) (ht : 0 < t) (hw : t < w) :
    0 < tail m d w t :=
  mul_pos (add_pos_of_pos_of_nonneg (mul_pos hm ht) hd) (sq_pos_of_pos (sub_pos.mpr hw))

namespace Readings

variable (f : Readings Y F E H a b u v p q r w m d)

include f

theorem common (t : ℝ) (ht : triple p q r t = 0) :
    Y.eval t = tail m d w t * ((t-u)*(t-v))^2 := by
  simpa only [ht,zero_mul,sub_zero] using f.lower t

theorem value_at_root (t : ℝ) (ha : a < t) (hb : b < t) (ht : triple p q r t = 0) :
    H.eval t = tail m d w t * weight a b u v t ^ 2 := by
  have he := f.upper t
  rw [ht,zero_mul,sub_zero,f.common t ht] at he
  rw [weight,div_pow,← mul_div_assoc,eq_div_iff
    (sq_pos_of_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))).ne']
  exact he.symm

theorem strict (h : Order a b u v p q r w) (hq : q ≤ z) (hr : z ≤ r) (hz : Y.eval z = 0) :
    q < z ∧ z < r ∧ 0 < triple p q r z := by
  have ht := h.vq.trans_le hq
  have hp := h.pq.trans_le hq
  have h₁ := tail_pos f.leading f.constant
    (h.start.trans (h.ab.trans (h.bp.trans hp))) (hr.trans_lt h.rw)
  have h₂ := mul_pos h₁ (sq_pos_of_pos
    (mul_pos (sub_pos.mpr (h.uv.trans ht)) (sub_pos.mpr ht)))
  have hn : triple p q r z ≠ 0 := by
    intro he
    exact h₂.ne' ((f.common z he).symm.trans hz)
  have h₃ : q < z := hq.lt_of_ne (by rintro rfl; simp [triple] at hn)
  have h₄ : z < r := hr.lt_of_ne (by rintro rfl; simp [triple] at hn)
  exact ⟨h₃,h₄,mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hp) (sub_neg.mpr h₃))
    (sub_pos.mpr h₄)⟩

theorem distance (h : Order a b u v p q r w) (hq : q ≤ z) (hr : z ≤ r) (hz : Y.eval z = 0)
    (sa : F.eval a + E.eval a < 0) (sb : 0 < F.eval b + E.eval b)
    (su : F.eval u < 0) (sv : 0 < F.eval v) :
    (1 - fraction a b u) * (1 - fraction a b v) <
      (1 - fraction a b p) * (1 - fraction a b r) := by
  obtain ⟨hz₁,hz₂,hz₃⟩ := f.strict h hq hr hz
  obtain ⟨T,B,hT,hB,ep,eq,er,he⟩ := interpolate h f.degree f.common
  have he₁ (t : ℝ) (ht : t < p) (hb : t = a ∨ t = b) : B.eval t = F.eval t + E.eval t := by
    have hh : 0 < triple p q r t := mul_pos (mul_pos (sub_pos.mpr ht)
      (sub_pos.mpr (ht.trans h.pq))) (sub_pos.mpr (ht.trans (h.pq.trans h.qr)))
    apply mul_left_cancel₀ hh.ne'
    have hn := f.upper t
    rw [he] at hn
    rcases hb with rfl | rfl <;> simpa [sub_eq_zero] using hn
  have he₂ (t : ℝ) (hp : p < t) (ht : t < q) (hu : t = u ∨ t = v) : B.eval t = F.eval t := by
    have hh : triple p q r t < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hp) (sub_pos.mpr ht)) (sub_pos.mpr (ht.trans h.qr))
    apply mul_left_cancel₀ hh.ne
    have hn := f.lower t
    rw [he] at hn
    rcases hu with rfl | rfl <;> simpa [sub_eq_zero] using hn
  have ha := he₁ a (h.ab.trans h.bp) (Or.inl rfl)
  have hb := he₁ b h.bp (Or.inr rfl)
  have hu := he₂ u h.pu (h.uv.trans h.vq) (Or.inl rfl)
  have hv := he₂ v (h.pu.trans h.uv) h.vq (Or.inr rfl)
  have hvz := h.vq.trans hz₁
  have hbz := h.bq.trans hz₁
  have hp := exterior hB h.ab h.bu h.uv hvz (ha.trans_lt sa) (hb.trans_gt sb)
    (hu.trans_lt su) (hv.trans_gt sv)
  have hl : T.eval z < 0 := by
    apply neg_of_mul_neg_right _ (mul_pos (mul_pos (sub_pos.mpr (h.ab.trans hbz))
      (sub_pos.mpr hbz)) (mul_pos (sub_pos.mpr (h.uv.trans hvz)) (sub_pos.mpr hvz))).le
    linarith only [he z,hz,mul_pos hz₃ hp]
  have hq' := h.start.trans (h.ab.trans h.bq)
  exact gap_order h hT f.hdeg f.htop hz₁ hz₂ hl (f.nonneg _ (hq'.trans hz₁)) ep eq er
    (fun t ht ↦ f.value_at_root t (h.ab.trans ht) ht)
    (tail_pos f.leading f.constant hq' (h.qr.trans h.rw))
    (tail_pos f.leading f.constant (hq'.trans h.qr) h.rw)

end Readings
end
end SPR.N8.Third
