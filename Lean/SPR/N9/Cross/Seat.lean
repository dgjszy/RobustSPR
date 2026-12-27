import SPR.N9.Cross.Rows
import SPR.N9.Cross.Pole
import SPR.N9.Cross.Reciprocal

/-!
# Both projections use the same point between the bands
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

structure Seat (o : ℝ) : Prop where
  d : L.d < o
  B : L.B < o
  h : o < L.h
  k : o < L.k

theorem choose : ∃ o, L.Seat o := by
  have hh : max L.d L.B < min L.h L.k :=
    max_lt (lt_min L.dh L.dk) (lt_min L.Bh L.Bk)
  obtain ⟨o,ho,he⟩ := exists_between hh
  exact ⟨o,(le_max_left _ _).trans_lt ho,(le_max_right _ _).trans_lt ho,
    he.trans_le (min_le_left _ _),he.trans_le (min_le_right _ _)⟩

variable {o g : ℝ}

theorem swap (s : L.Seat o) : L.flip.Seat o⁻¹ := by
  have hp := L.vpos.trans (L.vd.trans s.d)
  exact ⟨(inv_lt_inv₀ (hp.trans s.h) hp).mpr s.h,
    (inv_lt_inv₀ (hp.trans s.k) hp).mpr s.k,
    (inv_lt_inv₀ hp (L.vpos.trans L.vd)).mpr s.d,
    (inv_lt_inv₀ hp (L.ok.zpos _ _ _)).mpr s.B⟩

/-- Physical distances and both necessary inequalities in one orientation. -/
def read (hg : L.Pole g) (s : L.Seat o) : Half where
  n := L.right L.x
  t := L.left (-g)
  a := L.left L.a
  b := L.left L.b
  r := L.left L.r
  m := L.right L.m
  p := L.right L.p
  l := L.right L.z
  H := L.right L.h
  K := L.right L.d
  I := L.right o
  T := L.dt
  np := L.rp L.vx
  tp := L.lp ((neg_neg_of_pos hg.pos).trans L.vpos)
  lp := L.rp L.vz
  rp := L.lzero ▸ L.rl L.rpos L.rv
  ra := L.rl (L.rc.trans L.ca) (L.au.trans L.uv)
  ab := L.rl L.ab (L.bu.trans L.uv)
  Tp := L.tp
  gap := L.gap L.bu
  nH := L.rr L.hx L.vh
  nI := L.rr (s.h.trans L.hx) (L.vd.trans s.d)
  IK := L.rr s.d L.vd
  chord := L.saving hg s.d s.k
  cost := L.height hg
end Frame

end
end SPR.N9.Cross

