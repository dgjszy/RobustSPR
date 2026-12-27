import SPR.N8.Horizontal.Place

/-!
# A direct comparison using the three upper odd roots

At b the upper polynomial lies below the width and at w above it.
Move i and k to u and v and n to the fourth even root, increasing
the ratio. No interpolation or derivative information is needed.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y)

def Gate (A : Layout) := (A.u-A.b)*(A.v-A.b)*(A.δ-A.b) < (A.w-A.u)*(A.w-A.v)*(A.δ-A.w)

theorem prior {b w u i : ℝ} (hb : b < u) (hu : u ≤ i) (hi : i < w) :
    (w - i) / (i - b) ≤ (w - u) / (u - b) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hb.trans_le hu)) (sub_pos.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ((hb.trans_le hu).trans hi).le)]

theorem direct (A : Layout)
    (he : (A.i - A.b) * (A.k - A.b) * (A.n - A.b) < (A.i - A.w) * (A.k - A.w) * (A.n - A.w)) :
    Gate A := by
  have h₀ := A.ui.trans A.iβ
  have h₁ := A.iβ.trans A.βv
  have h₂ := A.bu.trans A.uv
  have h₃ := h₁.trans A.vw
  have h₄ := A.wg.trans A.gn
  have h₅ := prior A.bu A.ui.le h₃
  have h₆ := prior h₂ A.vk.le A.kw
  have h₇ : (A.n-A.w)/(A.n-A.b) ≤ (A.δ-A.w)/(A.δ-A.b) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (A.bw.trans h₄)) (sub_pos.mpr (A.bw.trans A.wδ))]
    linarith only [mul_pos (sub_pos.mpr A.bw) (sub_pos.mpr A.nδ)]
  have h₈ := mul_le_mul h₅ h₆
    (div_nonneg (sub_nonneg.mpr A.kw.le) (sub_nonneg.mpr (h₂.trans A.vk).le))
    (div_nonneg (sub_nonneg.mpr A.uw.le) (sub_nonneg.mpr A.bu.le))
  have h₉ := mul_le_mul h₈ h₇
    (div_nonneg (sub_nonneg.mpr h₄.le) (sub_nonneg.mpr (A.bw.trans h₄).le))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr A.uw.le) (sub_nonneg.mpr A.bu.le))
      (div_nonneg (sub_nonneg.mpr A.vw.le) (sub_nonneg.mpr h₂.le)))
  rw [← mul_div_mul_comm,← mul_div_mul_comm,← mul_div_mul_comm,← mul_div_mul_comm] at h₉
  have ha := mul_pos (mul_pos (sub_pos.mpr (A.bu.trans A.ui)) (sub_pos.mpr (h₂.trans A.vk)))
    (sub_pos.mpr (A.bw.trans h₄))
  have hb := mul_pos (mul_pos (sub_pos.mpr A.bu) (sub_pos.mpr h₂))
    (sub_pos.mpr (A.bw.trans A.wδ))
  exact (one_lt_div hb).mp (lt_of_lt_of_le ((one_lt_div ha).mpr (by linarith only [he])) h₉)

theorem gate : Gate (place R h) := by
  let A := place R h
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,cb,_,_,cw,_,_,sb,_,_,sw,_⟩ := hh
  have hn : (H K o false).eval A.b < 0 := by
    have ht := W.actual_odd o b
    rw [cb,sb] at ht
    exact ht
  have hp : 0 < (H K o false).eval A.w := by
    have ht := W.actual_odd o w
    rw [cw,sw] at ht
    exact ht
  have hd := (W.odd_width o).mono A.bp.le A.bw.le
  rw [← eval_gap,← eval_gap] at hd
  have he : (H K o true).eval A.b < (H K o true).eval A.w := by linarith only [hd,hp,hn]
  rw [W.odd_factor,W.odd_factor] at he
  exact direct A (lt_of_mul_lt_mul_left he (neg_pos.mpr (H_top K o W.stable true)).le)

namespace Layout

theorem outer {A : Layout} (h : Gate A) : A.u+ A.v < A.b + A.w := by
  have hp := mul_pos (sub_pos.mpr A.bu) (sub_pos.mpr (A.bu.trans A.uv))
  have ht := mul_lt_mul_of_pos_left (sub_lt_sub_left A.bw A.δ) hp
  have hc := lt_of_mul_lt_mul_right (ht.trans h) (sub_nonneg.mpr A.wδ.le)
  have hd := pos_of_mul_pos_right
    (show 0 < (A.w-A.b)*(A.b+A.w-(A.u+A.v)) by linarith only [hc])
    (sub_nonneg.mpr A.bw.le)
  exact sub_pos.mp hd

end Layout

end
end SPR.N8.Horizontal
