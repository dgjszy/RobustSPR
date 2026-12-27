import SPR.N8.Middle.Comparisons

/-!
# The two residual chords cannot coexist with the tangencies

Remove the three squared factors before comparing the two normalizations.
The first chord supplies a strict increase relative to zero. The second
supplies a decrease relative to the first weak root and a quantitative
improvement given by three of the late distance factors.
-/

namespace SPR.N8.Middle

open Polynomial SPR.General SPR.General.RadiusBound View Chord

noncomputable section

variable {K : Box 8} {W : Witness K} {d : Bool}
  {u v x y p q w r c s a h j k : ℝ} {P S V L : ℝ[X]}
  (b : Path W d u v x y p q w r c s a h j k) (hl : Quotient S L x y w)

include b hl in
private theorem early_chord (hu : 0 < L.eval u) (hv : 0 < L.eval v)
    (he : v / u * (Chord.dist u v x * Chord.dist u v y ^ 2) ≤ ratio u v S) :
    L.eval u / u < L.eval v / v := by
  obtain ⟨hx,hx'⟩ := dist_small b.uv b.vx
  have hy := (dist_small b.uv (b.vx.trans b.xy)).1
  obtain ⟨hw,hw'⟩ := dist_small b.uv (b.vx.trans (b.xy.trans (b.yp.trans (b.pq.trans b.qw))))
  rw [hl.ratio_eq,ratio,abs_of_pos hu,abs_of_pos hv] at he
  let D := Chord.dist u v
  have hm : 0 < D x * D y ^ 2 := mul_pos hx (pow_pos hy _)
  have hz : D w ^ 2 * D x < 1 := by
    exact (mul_lt_of_lt_one_right (pow_pos hw 2) hx').trans
      (pow_lt_one₀ hw.le hw' (by decide : (2 : ℕ) ≠ 0))
  have ht : v / u < L.eval v / L.eval u := by
    apply lt_of_mul_lt_mul_right _ hm.le
    refine he.trans_lt ?_
    calc
      _ = (L.eval v / L.eval u * (D x * D y ^ 2)) * (D w ^ 2 * D x) := by
        dsimp only [D]
        ring
      _ < _ := mul_lt_of_lt_one_right (mul_pos (div_pos hv hu) hm) hz
  rw [div_lt_div_iff₀ b.up hu] at ht
  rw [div_lt_div_iff₀ b.up (b.up.trans b.uv)]
  linarith only [ht]

include b hl in
private theorem late_chord (hp : 0 < L.eval p) (hq : 0 < L.eval q)
    (he : ratio p q S < Chord.dist p q r * Chord.dist p q s *
      Chord.dist p q (W.band d 1 true) * Chord.dist p q y ^ 2 * Chord.dist p q w ^ 2) :
    L.eval q / L.eval p * Chord.dist p q x ^ 2 <
      Chord.dist p q r * Chord.dist p q s * Chord.dist p q (W.band d 1 true) := by
  rw [hl.ratio_eq,ratio,abs_of_pos hp,abs_of_pos hq] at he
  have hz := mul_pos (sq_pos_of_pos (dist_pos b.yp b.pq))
    (sq_pos_of_pos (dist_small b.pq b.qw).1)
  apply lt_of_mul_lt_mul_right _ hz.le
  linarith only [he]

include b in
private theorem descending (hp : 0 < L.eval p)
    (he : L.eval q / L.eval p * Chord.dist p q x ^ 2 <
      Chord.dist p q r * Chord.dist p q s * Chord.dist p q (W.band d 1 true)) :
    L.eval q / (q - r) < L.eval p / (p - r) := by
  have hx := b.xy.trans b.yp
  have h₁ := b.rc.trans (b.cu.trans (b.uv.trans (b.vx.trans hx)))
  have h₂ := h₁.trans b.pq
  have hz := dist_pos hx b.pq
  have ht : L.eval q / L.eval p < Chord.dist p q r := by
    apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos hz).le
    refine he.trans_le ?_
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (left b.pq b.sx.le hx)
      (left b.pq (b.ov.trans b.vx).le hx) (dist_nonneg ..) hz.le) (dist_pos h₁ b.pq).le
  rw [Chord.dist,abs_of_pos (sub_pos.mpr h₁),abs_of_pos (sub_pos.mpr h₂),
    div_lt_div_iff₀ hp (sub_pos.mpr h₁)] at ht
  rw [div_lt_div_iff₀ (sub_pos.mpr h₂) (sub_pos.mpr h₁)]
  linarith only [ht]

include b hl in
/-- Incompatibility for the original spectrum Q, with its three known
double zeros and the given even width V. -/
theorem incompatible (hf : Four P r s h k) (hv : Width V)
    (pu : P.eval u < 0) (pv : P.eval v < 0)
    (zu : S.eval u + P.eval u * V.eval u = 0) (zv : S.eval v + P.eval v * V.eval v = 0)
    (hpos : ∀ t, 0 < t → 0 ≤ S.eval t + P.eval t * V.eval t)
    (hp : 0 < S.eval p) (hq : 0 < S.eval q)
    (early : v / u * (Chord.dist u v x * Chord.dist u v y ^ 2) ≤ ratio u v S)
    (late : ratio p q S < Chord.dist p q r * Chord.dist p q s *
      Chord.dist p q (W.band d 1 true) * Chord.dist p q y ^ 2 * Chord.dist p q w ^ 2) : False := by
  have huv := b.up.trans b.uv
  have hu := hl.pos (show 0 < S.eval u by
    linarith only [zu,mul_neg_of_neg_of_pos pu (hv.pos _ b.up)])
  have hv' := hl.pos (show 0 < S.eval v by
    linarith only [zv,mul_neg_of_neg_of_pos pv (hv.pos _ huv)])
  have hm := b.vx.trans b.xy
  have hvp := hm.trans b.yp
  have hp' := huv.trans hvp
  have hq' := hp'.trans b.pq
  have h₁ := ascent hl.degree hl.ray b.up b.uv hvp b.pq (early_chord b hl hu hv' early)
  have h₂ := late_chord b hl (hl.pos hp) (hl.pos hq) late
  have h₃ := descending b (hl.pos hp) h₂
  have hru := b.rc.trans b.cu
  obtain ⟨ha,hb,hab⟩ := controlled hl.degree (hl.ray.nonneg _ b.first.le) hru b.uv hvp b.pq
    hu hv' h₃
  have h₄ := b.yp.trans (b.pq.trans b.qh)
  have h₅ := b.yp.trans (b.pq.trans b.qw)
  have tu := tangent_identity hf hv hl b.up hru (b.uv.trans b.vs) (b.uv.trans b.vx)
    (b.uv.trans hm) (b.uv.trans (hm.trans h₅)) pu zu hpos
  have tv := tangent_identity hf hv hl huv (hru.trans b.uv) b.vs b.vx hm (hm.trans h₅)
    pv zv hpos
  obtain ⟨hs,ht⟩ := spacing hv b.up b.uv b.vs b.sx b.xy h₄ (h₄.trans b.hk) h₅ ha hb hab tu tv
  have hd := distance_product b.first hf.rs b.sx (W.band_pos d 1 true) (b.ov.trans b.vx)
    (b.xy.trans b.yp) b.pq (by linarith only [hs,ht,b.ov,hru])
  have hlt : q / p < L.eval q / L.eval p := by
    rw [div_lt_div_iff₀ hp' hq'] at h₁
    rw [div_lt_div_iff₀ hp' (hl.pos hp)]
    linarith only [h₁]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _))) (h₂.trans hd)

end
end SPR.N8.Middle
