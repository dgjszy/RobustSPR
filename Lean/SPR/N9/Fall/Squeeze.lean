import SPR.N9.Fall.Joint

/-!
# Two different low poles cannot share the required gain
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def Product : Prop := (F.s-F.c)*(F.ξ-F.c) < (F.c-F.a)^2

private theorem enough (hp : F.Product) :
    min F.r (F.ξ-F.η) * (1-F.Y) < F.Y * (F.v-F.a) := by
  have ha := F.aη
  have hm := (min_le_right F.r (F.ξ-F.η)).trans_lt (sub_lt_sub_left ha _)
  have hy : (1-F.Y)*(F.s-F.a) = F.s-F.c := by
    rw [sub_mul,one_mul,Y,div_mul_cancel₀ _ (sub_pos.mpr F.as).ne']
    ring
  have h₀ : F.Y*(F.s-F.a) = F.c-F.a := div_mul_cancel₀ _ (sub_pos.mpr F.as).ne'
  apply (mul_lt_mul_of_pos_right hm (sub_pos.mpr F.Ylt)).trans
  apply lt_trans _ (mul_lt_mul_of_pos_left (sub_lt_sub_right F.sv F.a) F.Yp)
  rw [h₀]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr F.as).le
  rw [mul_assoc,hy]
  unfold Product at hp
  linarith only [hp]

private theorem upper (u : Pin F.D 3 false) (h : F.Falls) (hc : F.Ceiling)
    (hr : 2 * F.c < u.t + F.r) :
    F.Y*F.a*(F.v-F.r) < F.r*(F.v-F.a) := by
  have hu : F.s < u.t := u.left 3 (by decide) (by decide)
  have hv : u.t < F.v := (u.before false false 1 (by decide) (by decide)).trans F.iv
  have h₁ := F.basic.joint u h hc
  have h₂ : (F.a-F.r)*(F.c-F.r) < (u.t-F.a)^2 := by
    have hh : F.c-F.r < u.t-F.a := by linarith only [hr,F.ac]
    rw [sq]
    exact mul_lt_mul ((sub_lt_sub_right F.ac _).trans hh) hh.le (sub_pos.mpr F.rc)
      (sub_pos.mpr (F.as.trans hu)).le
  have h₃ : (F.v-F.r)*(u.t-F.a) < (F.v-F.a)*(u.t-F.r) := by
    linarith only [mul_pos (sub_pos.mpr hv) (sub_pos.mpr F.ra)]
  have h₄ := mul_lt_mul_of_pos_right h₂ (mul_pos (sub_pos.mpr F.rv) F.rp)
  have h₅ := mul_lt_mul_of_pos_right h₃ (mul_pos (sub_pos.mpr (F.as.trans hu)) F.rp)
  have h₆ := mul_lt_mul_of_pos_right (sub_lt_sub_right hv F.a)
    (mul_pos (mul_pos (sub_pos.mpr F.av) (sub_pos.mpr (F.rs.trans hu))) F.rp)
  apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr (F.rs.trans hu)) (sub_pos.mpr F.av)).le
  linarith only [h₁,h₄,h₅,h₆]

private theorem lower (u : Pin F.D 3 false) (h : F.Falls) (hc : F.Ceiling)
    (hp : F.Product) (hr : F.r + F.α < F.ξ) :
    F.r*(F.v-F.a) < F.Y*F.a*(F.v-F.r) := by
  let e := min F.r (F.ξ-F.η)
  have he : F.Pole e := F.shifted hr
  have hs := he.le.trans_lt F.rc
  have ht := he.joint u h hc
  have hu : F.c < u.t := F.cs.trans (u.left 3 (by decide) (by decide))
  have hm := mul_lt_mul_of_pos_left (sub_lt_sub_left he.pos F.v)
    (mul_pos (mul_pos (sub_pos.mpr F.ra) (sub_pos.mpr hs)) he.pos)
  have hh := mul_lt_mul_of_pos_left (sub_lt_sub_right hu e)
    (mul_pos (mul_pos (sub_pos.mpr F.ra) F.end3.pos) he.pos)
  have hx : F.Y*F.a*(F.v-F.r)*(F.v-F.a) < (F.a-F.r)*F.v*e := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hs.trans hu)).le
    linarith only [ht,hm,hh]
  have hy : e*(1-F.Y) < F.Y*(F.v-F.a) := F.enough hp
  have h₁ := mul_lt_mul_of_pos_right hx (sub_pos.mpr F.Ylt)
  have h₂ := mul_lt_mul_of_pos_left hy (mul_pos (sub_pos.mpr F.ra) F.end3.pos)
  have h₃ := lt_of_mul_lt_mul_right
    (show F.a*(F.v-F.r)*(1-F.Y) * (F.Y*(F.v-F.a)) <
      (F.a-F.r)*F.v * (F.Y*(F.v-F.a)) by linarith only [h₁,h₂])
      (mul_pos F.Yp (sub_pos.mpr F.av)).le
  linarith only [h₃]

theorem reject (u : Pin F.D 3 false) (hc : F.Ceiling) (hp : F.Product)
    (hd : 2 * F.c < u.t + F.r) (hr : F.r + F.α < F.ξ) : ¬F.Falls := by
  intro h
  exact (F.upper u h hc hd).not_ge (F.lower u h hc hp hr).le

end Frame

end
end SPR.N9.Fall

