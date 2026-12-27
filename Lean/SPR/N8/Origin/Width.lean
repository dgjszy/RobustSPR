import SPR.N8.Origin.Budget
import SPR.N8.Reflection.Price
import SPR.N8.ThreePairs.Product
import SPR.N8.Head.Factor
import SPR.N8.ThreePairs.Signs

/-!
# Lower bound on the product of the late contacts

Read the upper-even quartic at c and h. The two early roots each
contribute at least h/c. The two later roots are inside the chord
and bounded above by f and g respectively. The true even width is
at most cubic in the original chart.
-/

namespace SPR.N8.Origin

open Polynomial SPR.General View Chord

noncomputable section

variable {x i b c j f g k h : ℝ}

theorem dist_pos {x y r : ℝ} (hr : r ≠ x) (hs : r ≠ y) : 0 < dist x y r :=
  div_pos (abs_pos.mpr (sub_ne_zero.mpr hs.symm)) (abs_pos.mpr (sub_ne_zero.mpr hr.symm))

theorem dist_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : dist x y 0 = y/x := by
  simp [Chord.dist,abs_of_pos hx,abs_of_pos hy]

theorem dist_mid {x y r : ℝ} (hx : x < r) (hy : r < y) : dist x y r = (y-r)/(r-x) := by
  rw [Chord.dist,abs_sub_comm x,abs_of_pos (sub_pos.mpr hx),abs_of_pos (sub_pos.mpr hy)]

private theorem product_lt (a : Order x i b c j f g k h)
    (hr : dist c h 0 * dist c h 0 * dist c h f * dist c h g < (h / c) ^ 3) :
    c*h < f*g := by
  have hgh := a.gk.trans a.kh
  have hfh := a.fg.trans hgh
  have hch := a.cf.trans hfh
  have hh := a.hp
  have hc := a.cp
  have hf := sub_pos.mpr a.cf
  have hg := sub_pos.mpr (a.cf.trans a.fg)
  rw [dist_zero hc hh,dist_mid a.cf hfh,dist_mid (a.cf.trans a.fg) hgh] at hr
  field_simp at hr
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hch).le
  linarith only [hr]

private theorem width_ratio_lt {P D : ℝ[X]} (hd : D.natDegree ≤ 3)
    (hn : ∀ n, 0 ≤ D.coeff n) (hc : 0 < c) (hch : c < h)
    (hpc : 0 < P.eval c) (hph : 0 < P.eval h)
    (h₁ : D.eval c < P.eval c) (h₂ : P.eval h < D.eval h) :
    ratio c h P < (h / c) ^ 3 := by
  have hh := hc.trans hch
  have hr := Reflection.width_ratio hd hn hc hch.le
  rw [div_le_div_iff₀ (pow_pos hh _) (pow_pos hc _)] at hr
  rw [ratio,abs_of_pos hph,abs_of_pos hpc,div_pow,div_lt_div_iff₀ hpc (pow_pos hc _)]
  linarith only [hr,mul_lt_mul_of_pos_right h₂ (pow_pos hc 3),
    mul_lt_mul_of_pos_right h₁ (pow_pos hh 3)]

/-- Endpoint signs and root positions suffice. The other two quartics
are not changed or reconstructed. -/
theorem width_order {K : Box 8} (W : Witness K) (a : Order x i b c j f g k h)
    (hc : W.band false 2 true < c) (hc' : c < W.band false 4 true)
    (hf : W.band false 4 true < f) (hg : W.band false 6 true < g)
    (h₁ : 0 < (E K false false).eval c) (h₂ : (E K false false).eval h < 0) :
    c*h < f*g := by
  have hp := E_zero W.stable false true
  have hn : E K false true ≠ 0 := by intro hz; simp [hz] at hp
  have H := W.even_four false true
  have hgh := a.gk.trans a.kh
  have hfh := a.fg.trans hgh
  have hlast := hg.trans hgh
  have hph : 0 < (E K false true).eval h := by
    rw [H.factor hn]
    have ht := (H.top hp (W.band_pos _ _ _)).1
    have h3 := H.hk.trans hlast
    have h2 := H.sh.trans h3
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ht (sub_neg.mpr (H.rs.trans h2)))
          (sub_neg.mpr h2)) (sub_neg.mpr h3)) (sub_neg.mpr hlast)
  have hh (t : ℝ) : (evenWidth K).eval t =
      (E K false true).eval t - (E K false false).eval t := by
    rw [← evenEnd_gap,eval_sub]
    rfl
  have hr := width_ratio_lt (evenWidth_degree K) (fun n ↦ (width_coeff_nonneg K n).1)
    a.cp (a.ck.trans a.kh) (W.even_middle false true hc hc') hph
    (by rw [hh]; linarith only [h₁]) (by rw [hh]; linarith only [h₂])
  rw [W.ratio_even] at hr
  apply product_lt a
  refine lt_of_le_of_lt ?_ hr
  have hch := a.ck.trans a.kh
  have h0 := left hch (W.band_pos false 0 true).le (H.rs.trans hc)
  have h1 := left hch (W.band_pos false 2 true).le hc
  have h2 := inside hc' hf.le hfh
  have h3 := inside (hc'.trans H.hk) hg.le hgh
  have aux (u v p q : ℝ) (hp : dist c h u ≤ dist c h p) (hq : dist c h v ≤ dist c h q) :
      dist c h u * dist c h v ≤ dist c h p * dist c h q :=
    mul_le_mul hp hq (dist_nonneg ..) (dist_nonneg ..)
  rw [mul_assoc (_*_ : ℝ),mul_assoc (_*_ : ℝ)]
  exact mul_le_mul (aux _ _ _ _ h0 h1) (aux _ _ _ _ h2 h3)
    (mul_nonneg (dist_nonneg ..) (dist_nonneg ..)) (mul_nonneg (dist_nonneg ..) (dist_nonneg ..))

end
end SPR.N8.Origin
