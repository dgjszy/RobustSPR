import SPR.N8.Infinity.Physical

/-!
# Common projective coordinates of the two windows

The three intervals separated by i and v have disjoint images. The
outer intervals are read in decreasing order. The middle interval uses
the negative of the same fractional linear function.
-/

namespace SPR.N8.Infinity

open Set

noncomputable section

/-- Coordinates of the ordered true and weak roots. -/
structure Chart where
  g : ℝ
  l : ℝ
  o : ℝ
  Y : ℝ
  A : ℝ
  Z : ℝ
  P : ℝ
  Q : ℝ
  F : ℝ
  R : ℝ
  H : ℝ
  O : ℝ
  T : ℝ
  C : ℝ
  gp : 0 < g
  gl : g < l
  lo : l ≤ o
  one : o < 1
  yp : 0 < Y
  ya : Y < A
  az : A < Z
  zp : Z < P
  qf : F < Q
  fr : R < F
  rh : H < R
  ho : O < H
  ot : T < O
  oc : C < O
  topt : 1 < T
  topc : 1 < C

namespace Chart

variable (c : Chart)

theorem lp : 0 < c.l := c.gp.trans c.gl
theorem op : 0 < c.o := c.lp.trans_le c.lo
theorem ap : 0 < c.A := c.yp.trans c.ya
theorem zpos : 0 < c.Z := c.ap.trans c.az
theorem pp : 0 < c.P := c.zpos.trans c.zp
theorem oo : 1 < c.O := c.topt.trans c.ot
theorem oh : 1 < c.H := c.oo.trans c.ho
theorem or₁ : 1 < c.R := c.oh.trans c.rh
theorem of₁ : 1 < c.F := c.or₁.trans c.fr
theorem oq : 1 < c.Q := c.of₁.trans c.qf
theorem qp : 0 < c.Q := zero_lt_one.trans c.oq
theorem fp : 0 < c.F := zero_lt_one.trans c.of₁
theorem rp : 0 < c.R := zero_lt_one.trans c.or₁
theorem hp : 0 < c.H := zero_lt_one.trans c.oh
theorem tp : 0 < c.T := zero_lt_one.trans c.topt
theorem cp : 0 < c.C := zero_lt_one.trans c.topc
theorem hq : c.H < c.Q := c.rh.trans (c.fr.trans c.qf)
theorem tq : c.T < c.Q := c.ot.trans (c.ho.trans c.hq)
theorem cq : c.C < c.Q := c.oc.trans (c.ho.trans c.hq)

end Chart

namespace Layout

variable (L : Layout) {x y : ℝ}

/-- Coordinate of a root, before changing the sign on the middle interval. -/
def χ (x : ℝ) := (L.i-x)/(L.v-x)

/-- A parameter pair x,y represents this physical abscissa when x+y is nonzero. -/
def atXY (x y : ℝ) := (L.v*x + L.i*y)/(x+y)

theorem decreasing (hxy : x < y) (ht : y < L.v ∨ L.v < x) : L.χ y < L.χ x := by
  have he : (L.i-y)*(L.v-x) < (L.i-x)*(L.v-y) := by
    nlinarith only [mul_pos (sub_pos.mpr L.iv) (sub_pos.mpr hxy)]
  rcases ht with ht | ht
  · exact (div_lt_div_iff₀ (sub_pos.mpr ht) (sub_pos.mpr (hxy.trans ht))).mpr he
  · rw [χ,χ,← neg_div_neg_eq,← neg_div_neg_eq (L.i-x) (L.v-x),
      neg_sub,neg_sub,neg_sub,neg_sub]
    apply (div_lt_div_iff₀ (sub_pos.mpr (ht.trans hxy)) (sub_pos.mpr ht)).mpr
    nlinarith only [he]

theorem above (h : L.v < x) : 1 < L.χ x := by
  apply (lt_div_iff_of_neg (sub_neg.mpr h)).mpr
  linarith only [L.iv]

/-- The chart is obtained without changing a single endpoint. -/
def chart : Chart := by
  have hcv := L.cp.trans L.pv
  have hmv := L.mc.trans hcv
  have hb := L.bm.trans hmv
  have hvf := L.vq.trans L.qf
  have hvr := hvf.trans L.fr
  refine ⟨L.χ L.a,L.χ L.l,L.i/L.v,-L.χ L.b,-L.χ L.m,-L.χ L.c,-L.χ L.p,
    L.χ L.q,L.χ L.f,L.χ L.r,L.χ L.s,L.χ L.ρ,L.χ L.τ,L.χ L.k,
    div_pos (sub_pos.mpr L.ai) (sub_pos.mpr (L.ai.trans L.iv)),
    L.decreasing L.la (.inl (L.ai.trans L.iv)),?_,(div_lt_one L.v_pos).mpr L.iv,
    neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr L.ib) (sub_pos.mpr hb)),
    neg_lt_neg (L.decreasing L.bm (.inl hmv)), neg_lt_neg (L.decreasing L.mc (.inl hcv)),
    neg_lt_neg (L.decreasing L.cp (.inl L.pv)),L.decreasing L.qf (.inr L.vq),
    L.decreasing L.fr (.inr hvf),L.decreasing L.rs (.inr hvr),L.decreasing L.sr (.inr L.vs),
    L.decreasing L.rt (.inr L.vr),L.decreasing L.rk (.inr L.vr),
    L.above (L.vr.trans L.rt),L.above (L.vr.trans L.rk)⟩
  rcases L.start.eq_or_lt with h | h
  · simp only [χ,← h,sub_zero,le_refl]
  · simpa only [χ,sub_zero] using
      (L.decreasing h (.inl (L.la.trans (L.ai.trans L.iv)))).le

theorem linear (x y : ℝ) (he : x + y ≠ 0) {z : ℝ} (hz : z ≠ L.v) :
    L.atXY x y - z = (L.v - z) * (x + L.χ z * y) / (x + y) := by
  have hn := sub_ne_zero.mpr hz.symm
  rw [atXY,χ]
  field_simp
  ring

end Layout

end
end SPR.N8.Infinity
