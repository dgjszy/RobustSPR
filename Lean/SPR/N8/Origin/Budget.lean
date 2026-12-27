import SPR.N8.Origin.Head

/-!
# The two incompatible bounds on the product of the late positions

The head price forces fg below jk. If the physical width also forces
fg above ch, the late ratio gives a lower bound at the same true head
position x. All pole comparisons are strict away from the two cases'
shared boundary fg = jk.
-/

namespace SPR.N8.Origin

noncomputable section

/-- Order of the true first odd root, three weak poles and five contacts. -/
structure Order (x i b c j f g k h : ℝ) : Prop where
  pos : 0 < x
  xi : x < i
  ib : i < b
  bc : b < c
  cj : c < j
  jf : j < f
  fg : f < g
  gk : g < k
  kh : k < h

variable {x i b c j f g k h m v : ℝ}

namespace Order

variable (a : Order x i b c j f g k h)
include a

theorem ic : i < c := a.ib.trans a.bc
theorem xc : x < c := a.xi.trans a.ic
theorem cf : c < f := a.cj.trans a.jf
theorem jk : j < k := a.jf.trans (a.fg.trans a.gk)
theorem ck : c < k := a.cj.trans a.jk
theorem xj : x < j := a.xc.trans a.cj
theorem xk : x < k := a.xj.trans a.jk
theorem ip : 0 < i := a.pos.trans a.xi
theorem bp : 0 < b := a.ip.trans a.ib
theorem cp : 0 < c := a.bp.trans a.bc
theorem jp : 0 < j := a.cp.trans a.cj
theorem kp : 0 < k := a.jp.trans a.jk
theorem hp : 0 < h := a.kp.trans a.kh

end Order

private theorem factor_bound {w t : ℝ} (ht : 0 < t) (htj : t < j) (hjf : j < f)
    (hfg : f < g) (hp : j * w ≤ f * g) : (j - t) * (w - t) < pair f g t := by
  apply lt_of_mul_lt_mul_left _ (ht.trans htj).le
  have h₁ := mul_nonneg (sub_pos.mpr htj).le (sub_nonneg.mpr hp)
  have h₂ := mul_pos ht (mul_pos (sub_pos.mpr hjf) (sub_pos.mpr (hjf.trans hfg)))
  unfold pair
  linarith only [h₁,h₂]

private theorem factor_fee {t s y : ℝ} (ht : 0 < t) (htj : t < j) (hjk : j < k)
    (hjf : j < f) (hfg : f < g) (hp : j * k ≤ f * g) (hs : 0 < s) (hy : 0 ≤ y) :
    y / s ≤ pair f g t * y / (s * (j - t) * (k - t)) := by
  have hd := mul_pos (mul_pos hs (sub_pos.mpr htj)) (sub_pos.mpr (htj.trans hjk))
  rw [div_le_div_iff₀ hs hd]
  have h := mul_le_mul_of_nonneg_right (factor_bound ht htj hjf hfg hp).le (mul_nonneg hy hs.le)
  linarith only [h]

/-- The same price excludes the large - product case, including equality. -/
theorem below (a : Order x i b c j f g k h) (hq : ∀ t, 0 < t → 0 ≤ quad m v t)
    (hp : pair f g c * quad m v c / ((c - i) * (j - c) * (k - c)) +
      pair f g x * quad m v x / ((i - x) * (j - x) * (k - x)) < c - x) : f * g < j * k := by
  by_contra! he
  have hc := factor_fee a.cp a.cj a.jk a.jf a.fg he (sub_pos.mpr a.ic) (hq _ a.cp)
  have hx := factor_fee a.pos a.xj a.jk a.jf a.fg he (sub_pos.mpr a.xi) (hq _ a.pos)
  exact hp.not_ge ((two_prices a.xi a.ic (hq _ a.ip)).trans (add_le_add hc hx))

/-- Compare two pairs of equal product around the true position x. -/
private theorem exchange {d w : ℝ} (hx : 0 < x) (hcd : c < d) (hdk : d < k)
    (hd : 0 < d) (hw : d * w = c * k) : (c - x) * (k - x) < (d - x) * (w - x) := by
  apply lt_of_mul_lt_mul_left _ hd.le
  have hh := mul_pos hx (mul_pos (sub_pos.mpr hcd) (sub_pos.mpr hdk))
  linear_combination hh - (d - x) * hw

private theorem expensive {d w : ℝ} (a : Order x i b c j f g k h)
    (hcd : c < d) (hdj : d < j) (hw : d * w = c * k) (hsmall : j * w ≤ f * g)
    (hQ : (d - x) ^ 2 ≤ quad m v x) :
    c - x < pair f g x * quad m v x / ((i - x) * (j - x) * (k - x)) := by
  have hxd := a.xc.trans hcd
  have hdx := sub_pos.mpr hxd
  have hjx := sub_pos.mpr a.xj
  have hkx := sub_pos.mpr a.xk
  have hi := sub_pos.mpr a.xi
  have hc := sub_pos.mpr a.xc
  have h₁ := exchange a.pos hcd (hdj.trans a.jk) (a.cp.trans hcd) hw
  have h₂ := factor_bound a.pos a.xj a.jf a.fg hsmall
  have h₃ := mul_lt_mul_of_pos_left h₁ hjx
  have h₄ := mul_lt_mul_of_pos_right h₂ hdx
  have h₅ : (c - x) * (j - x) * (k - x) < pair f g x * (d - x) := by linarith only [h₃,h₄]
  have hP := pair_pos (a.xj.trans a.jf) a.fg
  rw [lt_div_iff₀ (mul_pos (mul_pos hi hjx) hkx)]
  have h₆ := mul_lt_mul_of_pos_right h₅ hi
  have h₇ := mul_lt_mul_of_pos_left (sub_lt_sub_right (a.ic.trans hcd) x) (mul_pos hP hdx)
  have h₈ := mul_le_mul_of_nonneg_left hQ hP.le
  linarith only [h₆,h₇,h₈]

/-- The three original physical inequalities are inconsistent. -/
theorem impossible (a : Order x i b c j f g k h) (hq : ∀ t, 0 < t → 0 ≤ quad m v t)
    (hp : pair f g c * quad m v c / ((c - i) * (j - c) * (k - c)) +
      pair f g x * quad m v x / ((i - x) * (j - x) * (k - x)) < c - x)
    (hf : c * h < f * g)
    (hr : quad m v j * ((h - j) * k) ^ 2 < quad m v k * ((h - k) * j) ^ 2) : False := by
  have he := below a hq hp
  let d := j * k/h
  let w := c * h/j
  have hc : c < d := (lt_div_iff₀ a.hp).mpr (hf.trans he)
  have hj : d < j := (div_lt_iff₀ a.hp).mpr (mul_lt_mul_of_pos_left a.kh a.jp)
  have hd : d * h = j * k := div_mul_cancel₀ _ a.hp.ne'
  have hw : j * w = c * h := mul_div_cancel₀ _ a.jp.ne'
  have hdw : d * w = c * k := by
    apply mul_right_cancel₀ a.jp.ne'
    calc
      _ = d * (j * w) := by ring
      _ = c * k * j := by rw [hw]; linear_combination c * hd
  have h₁ := early_square (a.xc.trans hc) hj a.jk (hq _ (a.cp.trans hc)) (shifted_ratio hd hr)
  have h₂ := expensive a hc hj hdw (hw.le.trans hf.le) h₁
  have h₃ := div_nonneg (mul_nonneg (pair_pos a.cf a.fg).le (hq _ a.cp))
    (mul_pos (mul_pos (sub_pos.mpr a.ic) (sub_pos.mpr a.cj)) (sub_pos.mpr a.ck)).le
  exact hp.not_ge (h₂.le.trans (le_add_of_nonneg_left h₃))

end
end SPR.N8.Origin
