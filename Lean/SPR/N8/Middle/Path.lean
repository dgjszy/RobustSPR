import SPR.N8.Middle.Distances

/-!
# Pairing actual endpoint roots at 22 and 44

The two comparisons read opposite sides of the same interval family.
All root placements used by either comparison are listed in Path. Only
weak bounds are used between the reference and an unselected endpoint.
-/

namespace SPR.N8.Middle

open Polynomial SPR.General SPR.General.RadiusBound View Chord

noncomputable section

/-- Selected cuts, the seven weak roots, and the necessary band comparisons. -/
structure Path {K : Box 8} (W : Witness K) (d : Bool)
    (u v x y p q w r c s a h j k : ℝ) : Prop where
  first : 0 < r
  rc : r < c
  cu : c < u
  uv : u < v
  vs : v < s
  sx : s < x
  xy : x < y
  ya : y < a
  ap : a < p
  pq : p < q
  qh : q < h
  hj : h < j
  jk : j < k
  kw : k < w
  fc : W.band d 0 true ≤ c
  fj : W.band d 4 true ≤ j
  ho : h ≤ W.band d 5 false
  uo : u < W.band d 1 true
  fv : W.band d 2 true < v
  xf : x < W.band d 2 false
  oy : W.band d 3 true < y
  po : p < W.band d 3 false
  fq : W.band d 4 false < q
  qf : q < W.band d 6 false
  ow : W.band d 5 true < w

variable {K : Box 8} {W : Witness K} {d : Bool}
  {u v x y p q w r c s a h j k : ℝ} (b : Path W d u v x y p q w r c s a h j k)

namespace Path

include b

theorem up : 0 < u := b.first.trans (b.rc.trans b.cu)
theorem vx : v < x := b.vs.trans b.sx
theorem yp : y < p := b.ya.trans b.ap
theorem hk : h < k := b.hj.trans b.jk
theorem qw : q < w := b.qh.trans (b.hk.trans b.kw)
theorem ov : W.band d 1 true < v := (W.band_lt d (by decide)).trans b.fv

/-- The odd factors control the product at the first chord. -/
theorem early_product {Q : ℝ[X]} (hn : Q ≠ 0) (hd : Q.natDegree ≤ 3)
    (hc : Q.eval c = 0) (ha : Q.eval a = 0) (hj : Q.eval j = 0) :
    Chord.dist u v x * Chord.dist u v y ^ 2 * ratio u v (E K d true) ≤
      ratio u v Q * ratio u v (H K d true) := by
  have hca := b.cu.trans (b.uv.trans (b.vx.trans (b.xy.trans b.ya)))
  have haj := b.ap.trans (b.pq.trans (b.qh.trans b.hj))
  rw [ratio_triple hn hd hca haj hc ha hj,W.ratio_odd,W.ratio_even]
  let B := W.band d
  have h₁ : B 1 true < B 2 true := W.band_lt d (by decide)
  have h₂ : B 2 false < B 3 true := W.band_lt d (by decide)
  have h₃ : B 3 true < B 4 true := W.band_lt d (by decide)
  have h₄ : B 5 false < B 5 true := W.band_lt d (by decide)
  have h₅ : B 5 true < B 6 true := W.band_lt d (by decide)
  have h₆ := b.yp.trans (b.pq.trans (b.qh.trans_le (b.ho.trans h₄.le)))
  have hvy := b.vx.trans b.xy
  have f₁ := left b.uv b.fc b.cu
  have f₂ := inside b.uo h₁.le b.fv
  have f₃ := right b.uv (b.vx.trans (b.xf.trans (h₂.trans h₃))) b.fj
  have f₄ := right b.uv b.vx (b.xf.trans h₂).le
  have f₅ := right b.uv hvy b.ya.le
  have f₆ := right b.uv hvy h₆.le
  have f₇ := (dist_small b.uv (hvy.trans (h₆.trans h₅))).2.le
  let f := Chord.dist u v
  have ht : f (B 0 true) * f (B 2 true) * f (B 4 true) * f x * f y * f y * f (B 6 true) ≤
      f c * f (B 1 true) * f j * f (B 3 true) * f a * f (B 5 true) * 1 := by
    gcongr
    all_goals first | assumption | unfold f Chord.dist; positivity
  dsimp only [f,B] at ht
  convert ht using 1 <;> ring

/-- At the last chord the true lower odd endpoint absorbs three factors. -/
theorem late_product {P : ℝ[X]} (hn : P ≠ 0) (hd : P.natDegree ≤ 4)
    (hr : P.eval r = 0) (hs : P.eval s = 0) (hh : P.eval h = 0) (hk : P.eval k = 0) :
    ratio p q P * ratio p q (E K d false) * ratio p q (H K d true) ≤
      Chord.dist p q r * Chord.dist p q s * Chord.dist p q (W.band d 1 true) *
      Chord.dist p q y ^ 2 * Chord.dist p q w ^ 2 * ratio p q (H K d false) := by
  have hrs := b.rc.trans (b.cu.trans (b.uv.trans b.vs))
  have hsh := b.sx.trans (b.xy.trans (b.yp.trans (b.pq.trans b.qh)))
  rw [ratio_four hn hd hrs hsh b.hk hr hs hh hk,W.ratio_even,W.ratio_odd,W.ratio_odd]
  let B := W.band d
  have h₁ : B 0 false < B 1 false := W.band_lt d (by decide)
  have h₂ : B 1 false < B 2 false := W.band_lt d (by decide)
  have h₃ : B 2 false < B 3 true := W.band_lt d (by decide)
  have h₄ : B 3 false < B 4 false := W.band_lt d (by decide)
  have h₅ : B 5 false < B 5 true := W.band_lt d (by decide)
  have f₁ := left b.pq h₁.le (h₂.trans (h₃.trans (b.oy.trans b.yp)))
  have f₂ := inside b.po h₄.le b.fq
  have f₃ := right b.pq b.qh b.ho
  have f₄ := left b.pq (h₃.trans b.oy).le b.yp
  have f₅ := left b.pq b.oy.le b.yp
  have f₆ := right b.pq (b.qh.trans b.hk) b.kw.le
  have f₇ := right b.pq ((b.qh.trans_le b.ho).trans h₅) b.ow.le
  have f₈ := (dist_small b.pq b.qf).2.le
  let f := Chord.dist p q
  have ht : f (B 0 false) * f (B 4 false) * f h * f (B 2 false) * f (B 3 true) *
      f k * f (B 5 true) * f (B 6 false) * (f r * f s * f (B 1 true)) ≤
      f (B 1 false) * f (B 3 false) * f (B 5 false) * f y * f y * f w * f w * 1 *
      (f r * f s * f (B 1 true)) := by
    gcongr
    all_goals first | assumption | unfold f Chord.dist; positivity
  dsimp only [f,B] at ht
  convert ht using 1 <;> ring

end Path
end
end SPR.N8.Middle
