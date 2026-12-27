import SPR.N9.Triangle.Budget

/-!
# The price of the outer distance on the two low-root triangles

Here N is the sum of the outer distance and the even deficit. The
denominator of the fourth charge is N + M, where M = P + R - e.
The odd displacement is e - η, which cannot be enlarged to e - R.
-/

namespace SPR.N9.Triangle

variable {N M R P e η C X Q g : ℝ}

/-- The excess η - R pays for the missing displacement, using N ≥ R. -/
theorem offset (hr : 0 < R) (hn : R ≤ N) (hm : 0 < M) (hu : M ≤ 1 - R)
    (hx : 0 ≤ X) (hc : 1 ≤ C) (hq : 0 < Q) (he : Q + M = 1 - R)
    (hd : Q ≤ N + X) (hg : N ≤ g * (N + M)) :
    R * (C + X) * Q ≤ (1 - R) * (C * (R + X)) * g := by
  have hn' := hr.trans_le hn
  have hc' := zero_lt_one.trans_le hc
  have h₁ : R * (N + M) ≤ C * N := by
    linarith only [mul_le_mul_of_nonneg_left hu hr.le,
      mul_le_mul_of_nonneg_right hn (hm.le.trans hu),
      mul_le_mul_of_nonneg_right hc hn'.le]
  have h₂ : C * R * M + R * Q * (N + M) ≤ (1 - R) * C * N := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hq.le,
      mul_le_mul_of_nonneg_left hn (mul_pos hc' hm).le,
      congrArg (fun t : ℝ => t * C * N) he]
  apply le_of_mul_le_mul_right _ (add_pos hn' hm)
  have h₃ := mul_le_mul_of_nonneg_left hg
    (mul_pos (hm.trans_le hu) (mul_pos hc' (add_pos_of_pos_of_nonneg hr hx))).le
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hx,
    mul_le_mul_of_nonneg_left hd (mul_pos (mul_pos hr hc') hm).le,
    congrArg (fun t : ℝ => t * C * R * N) he]

/-- Both estimates use the same outer-distance lower bound. -/
theorem tight (hr : 0 < R) (hp : R < P) (hw : P + R < 1) (he : e < P)
    (hd : 1 ≤ P + 2 * R) (ht : P * R ≤ (1 - P - R) * N)
    (hg : N ≤ g * (N + (P + R - e))) :
    e ≤ (1 - R) * g ∧ P * (1 - P) ≤ (1 - R) * (1 - e) * g := by
  have hh := hr.trans hp
  have hs : 0 < 1 - P - R := by linarith only [hw]
  have hn : P ≤ N := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [ht,mul_le_mul_of_nonneg_right hd hh.le]
  have ha : P * (N + R) ≤ (1 - R) * N := by linarith only [ht]
  have hM : 0 < N + (P + R - e) := by linarith only [hn,he,hr,hh]
  have h₁ : 0 < 1 - R := by linarith only [hw,hh]
  have h₂ : 0 < 1 - P := by linarith only [hw,hr]
  have h₃ := mul_le_mul_of_nonneg_left hg h₁.le
  have h₄ : P * (1 - P) ≤ (1 - R) * N := by
    linarith only [ha,mul_le_mul_of_nonneg_left hn hh.le,
      mul_le_mul_of_nonneg_left hd hh.le,mul_pos hh (sub_pos.mpr hp)]
  constructor
  · apply le_of_mul_le_mul_right _ hM
    linarith only [ha,h₃,mul_pos (sub_pos.mpr he)
      (show 0 < N + R - e by linarith only [hn,hr,he])]
  · apply le_of_mul_le_mul_right _ hM
    linarith only [mul_le_mul_of_nonneg_left h₄ (sub_pos.mpr he).le,
      mul_le_mul_of_nonneg_left ha h₂.le,
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1 - e by linarith only [he,h₂])]

theorem outer (hr : 0 < R) (hp : R < P) (hw : P + R < 1)
    (ht : P * R ≤ (1 - P - R) * N) (hδ : 1 - P - R ≤ N) : R ≤ N := by
  rcases le_total R (1 - P - R) with h | h
  · exact h.trans hδ
  apply le_of_mul_le_mul_left _ (show 0 < 1 - P - R by linarith only [hw])
  exact (mul_le_mul_of_nonneg_right (h.trans hp.le) hr.le).trans ht

end SPR.N9.Triangle
