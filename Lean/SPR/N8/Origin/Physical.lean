import SPR.N8.Origin.Spectra
import SPR.N8.Origin.Product

/-!
# Direct elimination on the same octic box

There is no continuation of the poles or the spectra. The first
actual upper odd root supplies a head price. The true width and
the odd product on the last two poles supply the other two inputs.
-/

namespace SPR.N8.Witness.OneEnd

open Polynomial SPR.General SPR.General.RadiusBound View Third

noncomputable section

variable {K : Box 8} {W : Witness K} (R : W.OneEnd false)
  {b c f g h : ℝ}

/-- Only the following bounds are needed beyond the strict pole order. -/
structure Layout (b c f g h : ℝ) : Prop where
  ib : R.root 1 < b
  bc : b < c
  cs : c < R.root 2
  tf : R.root 4 < f
  fg : f < g
  gk : g < R.root 5
  kh : R.root 5 < h
  by' : b < W.band false 3 true
  yc : W.band false 3 true < c
  fz : f < W.band false 5 true
  zg : W.band false 5 true < g
  early : W.band false 2 true < c
  late : c < W.band false 4 true
  third : W.band false 4 true < f
  fourth : W.band false 6 true < g

private theorem upper_price {u m v : ℝ}
    (a : Origin.Order (W.band false 1 true) (R.root 1) b c (R.root 3) f g (R.root 5) h)
    (hf : (E K false true).eval f < 0) (hg : 0 < (E K false true).eval g)
    (hc : 0 < (E K false false).eval c) (zc : (R.sheet false).eval c = 0)
    (hu : u ≤ 0) (hq : ∀ t, 0 < t → 0 ≤ Origin.quad m v t)
    (hX : ∀ t, (R.sheet true).eval t = (t - u) * Origin.quad m v t * ((t - f) * (t - g)) ^ 2) :
    let x := W.band false 1 true
    let i := R.root 1
    let j := R.root 3
    let k := R.root 5
    Origin.pair f g c * Origin.quad m v c / ((c - i) * (j - c) * (k - c)) +
      Origin.pair f g x * Origin.quad m v x / ((i - x) * (j - x) * (k - x)) < c - x := by
  apply Origin.price (W.even_four false true).degree (evenEnd_top K true)
    (E_zero W.stable false true) hf hg a.pos a.xi a.ic a.cj a.jf a.fg a.gk hu hq
  · have he := hX c
    rw [eval_sheet,triple] at zc he
    have hh := mul_pos (mul_pos (mul_pos (sub_pos.mpr a.ic) (sub_pos.mpr a.cj))
      (sub_pos.mpr a.ck)) hc
    unfold Origin.pair
    linarith only [zc,he,hh]
  · have he := hX (W.band false 1 true)
    rw [eval_sheet,head_zero,triple] at he
    unfold Origin.pair
    linarith only [he]

/-- The five selected contacts are inconsistent on a direct origin chart. -/
theorem no_layout (n : Fin W.chart.rows) (a : R.Layout b c f g h)
    (hc : 0 < (E K false false).eval c) (hh : (E K false false).eval h < 0)
    (hf : (E K false true).eval f < 0) (hg : 0 < (E K false true).eval g)
    (zb : (R.sheet false).eval b = 0) (zc : (R.sheet false).eval c = 0)
    (zf : (R.sheet true).eval f = 0) (zg : (R.sheet true).eval g = 0)
    (zh : (R.sheet false).eval h = 0) : False := by
  have hb := (R.root_pos 1).trans a.ib
  have hcf := a.cs.trans ((R.mono (show (2 : Fin 6) < 4 by decide)).trans a.tf)
  have hch := hcf.trans (a.fg.trans (a.gk.trans a.kh))
  obtain ⟨l,d,hl,hd,hS⟩ := (R.properties false).lower hb a.bc hch zb zc zh
  have ho : Origin.Order (W.band false 1 true) (R.root 1) b c (R.root 3) f g (R.root 5) h :=
    ⟨W.band_pos _ _ _,R.before_first a.ib a.bc hch hl hd hS,a.ib,a.bc,
      a.cs.trans (R.mono (by decide)),(R.mono (by decide)).trans a.tf,a.fg,a.gk,a.kh⟩
  obtain ⟨u,m,v,hu,hq,hX⟩ := R.quadratic (ho.cp.trans hcf) a.fg zf zg
  refine Origin.impossible ho hq (R.upper_price ho hf hg hc zc hu hq hX)
    (Origin.width_order W ho a.early a.late a.third a.fourth hc hh) ?_
  apply Origin.late_ratio ho hl hd hu hq hS hX
  · rw [R.pole false 3 (by simp),R.pole true 3 (by simp)]
  · rw [R.pole false 5 (by simp),R.pole true 5 (by simp)]
  · rw [R.odd_ratio false n]
    exact Origin.six ho (R.root_pos _) (R.mono (by decide)) a.by' a.yc a.cs
      (R.mono (by decide)) (R.mono (by decide)) a.tf a.fz a.zg

end
end SPR.N8.Witness.OneEnd
