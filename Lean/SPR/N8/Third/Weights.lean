import SPR.N8.Third.Nodes

/-!
# The strict product order forced by the three interpolation weights

The cubic left after removing the two early double zeros has nonnegative
top coefficient. Subtract a multiple of the interpolating quadratic and
apply its interior sign rule to the third true odd root.
-/

namespace SPR.N8.Third

open Polynomial

noncomputable section

/-- The change of scale for the first-order comparison. -/
def fraction (a b t : ℝ) := (b-a)/(t-a)

variable {a b u v p q r w z : ℝ} {T H : ℝ[X]} {M : ℝ → ℝ}

theorem Order.pq (h : Order a b u v p q r w) : p < q := h.pu.trans (h.uv.trans h.vq)
theorem Order.bq (h : Order a b u v p q r w) : b < q := h.bp.trans h.pq
theorem Order.bu (h : Order a b u v p q r w) : b < u := h.bp.trans h.pu

private theorem relative (h : Order a b u v p q r w)
    (hT : T.natDegree ≤ 2) (hH : H.natDegree ≤ 3) (hc : 0 ≤ H.coeff 3)
    (hq : q < z) (hr : z < r) (ht : T.eval z < 0) (hh : 0 ≤ H.eval z)
    (ep : T.eval p = M p * weight a b u v p) (eq : T.eval q = M q * weight a b u v q)
    (er : T.eval r = M r * weight a b u v r)
    (he : ∀ t, b < t → triple p q r t = 0 → H.eval t = M t * weight a b u v t ^ 2)
    (hm : 0 < M q) (hn : 0 < M r) :
    weight a b u v p < weight a b u v q ∨ weight a b u v p < weight a b u v r := by
  by_contra! hs
  let s := weight a b u v
  have hp : 0 < s p := div_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr h.pu) (sub_neg.mpr (h.pu.trans h.uv)))
    (mul_pos (sub_pos.mpr (h.ab.trans h.bp)) (sub_pos.mpr h.bp))
  have hp' (t : ℝ) (ht : v < t) : 0 < s t :=
    div_pos (mul_pos (sub_pos.mpr (h.uv.trans ht)) (sub_pos.mpr ht))
      (mul_pos (sub_pos.mpr (h.ab.trans (h.bu.trans (h.uv.trans ht))))
        (sub_pos.mpr (h.bu.trans (h.uv.trans ht))))
  let N := H - C (s p)*T
  have hd' : (C (s p)*T).natDegree ≤ 2 := (natDegree_C_mul_le ..).trans hT
  have hd : N.natDegree ≤ 3 := (natDegree_sub_le _ _).trans
    (max_le hH (hd'.trans (by decide)))
  have h₀ : 0 ≤ N.coeff 3 := by
    rw [show N.coeff 3 = H.coeff 3 by
      simp only [N,coeff_sub,coeff_eq_zero_of_natDegree_lt (hd'.trans_lt (by decide : 2 < 3)),
        sub_zero]]
    exact hc
  have h₁ (t : ℝ) (hb : b < t) (ht : triple p q r t = 0) (en : T.eval t = M t * s t) :
      N.eval t = M t * s t * (s t - s p) := by
    simp only [N,eval_sub,eval_mul,eval_C,he t hb ht,en,s]
    ring
  have h₂ : N.eval p = 0 := by rw [h₁ p h.bp (by simp [triple]) ep,sub_self,mul_zero]
  have h₃ : N.eval q ≤ 0 := by
    rw [h₁ q h.bq (by simp [triple]) eq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hm (hp' q h.vq)).le (sub_nonpos.mpr hs.1)
  have h₄ : N.eval r ≤ 0 := by
    rw [h₁ r (h.bq.trans h.qr) (by simp [triple]) er]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hn (hp' r (h.vq.trans h.qr))).le
      (sub_nonpos.mpr hs.2)
  have h₅ := interior hd h₀ h.pq hq hr h₂ h₃ h₄
  simp only [N,eval_sub,eval_mul,eval_C] at h₅
  linarith only [h₅,hh,mul_neg_of_pos_of_neg hp ht]

theorem fraction_lt (hab : a < b) (hbu : b < u) : fraction a b u < 1 :=
  (div_lt_one (sub_pos.mpr (hab.trans hbu))).mpr (sub_lt_sub_right hbu _)

theorem fraction_pos (hab : a < b) (hbu : b < u) : 0 < fraction a b u :=
  div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbu))

theorem fraction_anti (hab : a < b) (hbu : b < u) (huv : u < v) :
    fraction a b v < fraction a b u :=
  div_lt_div_of_pos_left (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbu)) (sub_lt_sub_right huv _)

theorem complement (hab : a < b) (hbu : b < u) :
    1 - fraction a b u = (u-b)/(u-a) := by
  have h₁ := sub_pos.mpr (hab.trans hbu)
  unfold fraction
  field_simp
  ring

private theorem ratio_order (h : Order a b u v p q r w) {t : ℝ} (hpt : p < t)
    (htr : t ≤ r) (hh : weight a b u v p < weight a b u v t) :
    (1 - fraction a b u) * (1 - fraction a b v) <
      (1 - fraction a b p) * (1 - fraction a b r) := by
  have hbt := h.bp.trans hpt
  have hb := sub_pos.mpr hbt
  have ha := sub_pos.mpr (h.ab.trans hbt)
  have hp := sub_pos.mpr (h.ab.trans h.bp)
  have h₁ := sub_pos.mpr h.bp
  have h₂ := sub_pos.mpr (h.ab.trans h.bu)
  have h₃ := sub_pos.mpr (h.ab.trans (h.bu.trans h.uv))
  rw [weight,weight,div_lt_div_iff₀ (mul_pos hp h₁) (mul_pos ha hb)] at hh
  have hs : fraction a b r ≤ fraction a b t := by
    rcases htr.eq_or_lt with rfl | h'
    · exact le_rfl
    · exact (fraction_anti h.ab hbt h').le
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1)
    (sub_nonneg.mpr (fraction_lt h.ab h.bp).le))
  rw [complement h.ab h.bu,complement h.ab (h.bu.trans h.uv),complement h.ab h.bp,
    complement h.ab hbt,div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos h₂ h₃) (mul_pos hp ha)]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hpt).le
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr h.ab)]

/-- The order comparison needed in the normalized derivative test. -/
theorem gap_order (h : Order a b u v p q r w)
    (hT : T.natDegree ≤ 2) (hH : H.natDegree ≤ 3) (hc : 0 ≤ H.coeff 3)
    (hq : q < z) (hr : z < r) (ht : T.eval z < 0) (hh : 0 ≤ H.eval z)
    (ep : T.eval p = M p * weight a b u v p) (eq : T.eval q = M q * weight a b u v q)
    (er : T.eval r = M r * weight a b u v r)
    (he : ∀ t, b < t → triple p q r t = 0 → H.eval t = M t * weight a b u v t ^ 2)
    (hm : 0 < M q) (hn : 0 < M r) :
    (1 - fraction a b u) * (1 - fraction a b v) <
      (1 - fraction a b p) * (1 - fraction a b r) := by
  rcases relative h hT hH hc hq hr ht hh ep eq er he hm hn with e | e
  · exact ratio_order h h.pq h.qr.le e
  · exact ratio_order h (h.pq.trans h.qr) le_rfl e

end
end SPR.N8.Third
