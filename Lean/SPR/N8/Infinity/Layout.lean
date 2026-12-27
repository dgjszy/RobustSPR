import SPR.N8.Infinity.LastPair

/-!
# Ordered variables for the two infinity words

The three roots of each weak block alternate. The lower endpoint has
one root possibly at zero and three further strict roots. In particular
the last true root and the last second-axis root need not be ordered.
-/

namespace SPR.N8.Infinity

open Polynomial Set SPR.General

noncomputable section

/-- Physical positions used by the two lower sheets. The symbols A, R and C
in the projective calculation correspond to m, r and k here. -/
structure Layout where
  l : ℝ
  a : ℝ
  i : ℝ
  b : ℝ
  m : ℝ
  c : ℝ
  p : ℝ
  v : ℝ
  q : ℝ
  f : ℝ
  r : ℝ
  s : ℝ
  ρ : ℝ
  τ : ℝ
  k : ℝ
  start : 0 ≤ l
  la : l < a
  ai : a < i
  ib : i < b
  bm : b < m
  mc : m < c
  cp : c < p
  pv : p < v
  vq : v < q
  qf : q < f
  fr : f < r
  rs : r < s
  sr : s < ρ
  rt : ρ < τ
  rk : ρ < k

namespace Layout

variable (L : Layout)

theorem a_pos : 0 < L.a := L.start.trans_lt L.la
theorem i_pos : 0 < L.i := L.a_pos.trans L.ai
theorem ip : L.i < L.p := L.ib.trans (L.bm.trans (L.mc.trans L.cp))
theorem iv : L.i < L.v := L.ip.trans L.pv
theorem p_pos : 0 < L.p := L.i_pos.trans L.ip
theorem v_pos : 0 < L.v := L.p_pos.trans L.pv
theorem q_pos : 0 < L.q := L.v_pos.trans L.vq
theorem qs : L.q < L.s := L.qf.trans (L.fr.trans L.rs)
theorem vs : L.v < L.s := L.vq.trans L.qs
theorem vr : L.v < L.ρ := L.vs.trans L.sr

/-- First weak cubic with its positive scale removed. -/
def g (x : ℝ) := (L.i-x)*(L.v-x)*(L.ρ-x)

/-- Second weak cubic with its positive scale removed. -/
def h (x : ℝ) := (L.p-x)*(L.q-x)*(L.τ-x)

/-- Lower second endpoint with its positive scale removed. -/
def t (x : ℝ) := (x-L.l)*(L.m-x)*(L.r-x)*(L.k-x)

theorem h_neg {x : ℝ} (hx : x ∈ Ioo L.p L.q) : L.h x < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hx.1) (sub_pos.mpr hx.2))
    (sub_pos.mpr (hx.2.trans (L.qs.trans (L.sr.trans L.rt))))

theorem t_neg {x : ℝ} (hx : x ∈ Icc L.p L.q) : L.t x < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (sub_pos.mpr (((L.la.trans L.ai).trans L.ip).trans_le hx.1))
    (sub_neg.mpr ((L.mc.trans L.cp).trans_le hx.1)))
    (sub_pos.mpr (hx.2.trans_lt (L.qf.trans L.fr))))
    (sub_pos.mpr (hx.2.trans_lt (L.qs.trans (L.sr.trans L.rk))))

end Layout

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ} (S : FiniteSystem K b .infinity p q)

/-- A realization uses the actual physical contacts, without any change
of scales between different contacts. -/
structure Realized (L : Layout) : Prop where
  a : L.a = point S 0
  b₁ : L.b = point S 1
  c : L.c = point S 2
  f : L.f = point S 5
  s : L.s = point S 6
  first : Three (G b (turnGrid p)) L.i L.v L.ρ
  second : Three (B b (turnGrid p)) L.p L.q L.τ
  low : Middle.Four (T K (turnGrid p) false) L.l L.m L.r L.k
  left : 0 < (T K (turnGrid p) true).eval L.p
  right : 0 < (T K (turnGrid p) true).eval L.q

/-- Both infinity words supply the same ordered layout and both purchases. -/
theorem realize : ∃ L, Realized S L := by
  obtain ⟨⟨i,hi,zi⟩,⟨v,hv,zv⟩,⟨ρ,hρ,zρ⟩,⟨x,hx,zx⟩,⟨y,hy,zy⟩,⟨τ,hτ,zτ⟩⟩ :=
    cubicRoots S
  have hrt := last_pair_order S hρ hτ zρ zτ
  have hB := second_three S hx hy hτ zx zy zτ
  have hG := Three.of_roots (cubics (seven S) (turnGrid p)).1
    ((hi.2.trans (ordered S (by decide : (1 : Fin 8) < 3))).trans hv.1)
    (hv.2.trans (ordered S (by decide : (4 : Fin 8) < 6))) hρ.1 zi zv zρ
    (axisSigns S 6).1
  have hb := hB.after_second
    ((hy.2.trans (ordered S (by decide : (5 : Fin 8) < 6))).trans hρ.1) hrt
  have hp := pos_of_mul_pos_right
    (root_product S false ((point_pos S 6).trans hρ.1) zρ) hb.le
  obtain ⟨l,m,r,k,hl,hm,hr,hk,hT⟩ := (ends S.bands.stable (turnGrid p) false).split
    (point_pos S 0) (ordered S (by decide : (0 : Fin 8) < 1)).le
    (ordered S (by decide : (1 : Fin 8) < 2)) (ordered S (by decide : (2 : Fin 8) < 5)).le
    (ordered S (by decide : (5 : Fin 8) < 6)) hρ.1.le
    (quarticSigns S 0) (quarticSigns S 1) (quarticSigns S 2) (quarticSigns S 5)
    (quarticSigns S 6) hp
  have hu := upper_positive S
  exact ⟨⟨l,point S 0,i,point S 1,m,point S 2,x,v,y,point S 5,r,point S 6,ρ,τ,k,
    hl.1,hl.2,hi.1,hi.2,hm.1,hm.2,hx.1,hx.2.trans hv.1,hv.2.trans hy.1,
    hy.2,hr.1,hr.2,hρ.1,hrt,hk⟩,rfl,rfl,rfl,rfl,rfl,hG,hB,hT,
    hu.1 x ⟨((ordered S (by decide : (0 : Fin 8) < 2)).trans hx.1).le,hx.2.le⟩,
    hu.2 y ⟨hy.1.le,(hy.2.trans (ordered S (by decide : (5 : Fin 8) < 7))).le⟩⟩

end
end SPR.N8.Infinity
