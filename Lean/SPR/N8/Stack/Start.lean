import SPR.N8.Stack.Tail

/-!
# Keeping the last lower odd root as the comparison point
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

private theorem start {A : Central.Layout} {G : ℝ} (hx : A.x < G) (hg : G < A.N)
    (h : high A A.x < high A G) : starts A G := by
  let f := Chord.dist A.x G
  have hu := A.uv.trans A.vx
  have hi := A.ξb.trans A.bu
  have hb := A.βv.trans A.vx
  have he : 1 < f A.ξ*f A.β*f A.N := by
    have h₁ := sub_pos.mpr (hi.trans hu)
    have h₂ := sub_pos.mpr hb
    have h₃ := sub_pos.mpr (hx.trans hg)
    simp only [f,Chord.dist,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos
      (sub_pos.mpr ((hi.trans hu).trans hx)),abs_of_pos (sub_pos.mpr (hb.trans hx)),
      abs_sub_comm G A.N,abs_sub_comm A.x A.N,abs_of_pos h₃,abs_of_pos (sub_pos.mpr hg)]
    unfold high at h
    field_simp
    linarith only [h]
  have ht := he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul (left hx hi.le hu)
    (left hx A.βv.le A.vx) (dist_nonneg _ _ _) (dist_nonneg _ _ _)) (dist_nonneg _ _ _))
  have h₁ := sub_pos.mpr hu
  have h₂ := sub_pos.mpr A.vx
  have h₃ := sub_pos.mpr (hx.trans hg)
  simp only [f,Chord.dist,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos (sub_pos.mpr (hu.trans hx)),
    abs_of_pos (sub_pos.mpr (A.vx.trans hx)),abs_sub_comm G A.N,abs_sub_comm A.x A.N,
    abs_of_pos h₃,abs_of_pos (sub_pos.mpr hg)] at ht
  field_simp at ht
  unfold starts
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hx).le
  linarith only [ht]

theorem start_at (hg : (place W R h).h < W.band o 5 false) :
    starts (place W R h) (W.band o 5 false) := by
  let A := place W R h
  let G := W.band o 5 false
  have hx := A.xy.trans (A.yh.trans hg)
  have he := (W.odd_width o).mono A.xp.le hx.le
  have hz : (H K o false).eval G = 0 := by rw [W.odd_factor]; simp [G]
  have hs : (H K o false).eval A.x < 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cx,_,_,_,_,_,sx,_⟩ := h
    have ht := W.actual_odd o x
    rw [cx,sx] at ht
    exact ht
  rw [← eval_gap,← eval_gap,hz] at he
  have ht : (H K o true).eval A.x < (H K o true).eval G := by linarith only [he,hs]
  rw [W.odd_factor,W.odd_factor] at ht
  exact start hx (W.band_lt o (by decide))
    (lt_of_mul_lt_mul_left ht (neg_pos.mpr (H_top K o W.stable true)).le)

end
end SPR.N8.Stack
