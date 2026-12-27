import SPR.N9.Split.Lift
import SPR.N9.Split.Shifted

/-!
# Interpolation of the two separated upper roots
-/

namespace SPR.N9.Split

noncomputable section

/-- The lower comparison point x lies between the two shifted upper
roots. It need not itself be a root on this channel. -/
structure Window where
  S : Scale
  pos : S.Positive
  x : ℝ
  zx : S.z < x
  xy : x < S.y

namespace Window

variable (W : Window)

def c := (W.S.x - W.x)/(1 - W.x)
def e := (W.x - W.S.z)/(1 - W.x)
def q (t : ℝ) := (W.x - t)/(1 - W.x)
def u := (W.S.y - W.x)/(W.S.x - W.x)
def actual (t : ℝ) := (W.S.y - t)/(W.x - t) * (W.S.price t + W.S.bonus t)

theorem xp : 0 < W.x := W.S.zz.trans W.zx
theorem xj : W.x < W.S.x := W.xy.trans W.S.yx
theorem xu : W.x < 1 := W.xj.trans W.S.lt
theorem g : 0 < 1 - W.x := sub_pos.mpr W.xu
theorem cp : 0 < W.c := div_pos (sub_pos.mpr W.xj) W.g
theorem cu : W.c < 1 := (div_lt_one W.g).mpr (sub_lt_sub_right W.S.lt _)
theorem ep : 0 < W.e := div_pos (sub_pos.mpr W.zx) W.g
theorem up : 0 < W.u := div_pos (sub_pos.mpr W.xy) (sub_pos.mpr W.xj)
theorem uu : W.u < 1 :=
  (div_lt_one (sub_pos.mpr W.xj)).mpr (sub_lt_sub_right W.S.yx _)
theorem qp {t : ℝ} (h : t < W.x) : 0 < W.q t := div_pos (sub_pos.mpr h) W.g

theorem compare : W.S.χ < W.c := by
  rw [Scale.χ,c,div_lt_div_iff₀ (sub_pos.mpr W.S.yu) W.g]
  linarith only [mul_pos (sub_pos.mpr W.S.lt) (sub_pos.mpr W.xy)]

variable {t : ℝ}

theorem factor (ht : t < W.x) :
    (W.S.y - t)/(W.x - t) = 1 + W.c / W.q t * W.u := by
  have hg := W.g.ne'
  have hw := (sub_pos.mpr ht).ne'
  have hx := (sub_pos.mpr W.xj).ne'
  unfold c q u
  field_simp
  ring

theorem increment (ht : t < W.x) :
    inc W.c W.e (W.q t) * (1-W.u) =
      W.S.B / (1 + W.S.x - W.x - W.S.z) / (1-t) := by
  have hg := W.g.ne'
  have hx := (sub_pos.mpr W.xj).ne'
  have hi := (sub_pos.mpr (ht.trans W.xu)).ne'
  have hm : 0 < 1 + W.S.x - W.x - W.S.z := by linarith only [W.xj,W.S.zu]
  have he : W.c + W.e = (W.S.x - W.S.z)/(1-W.x) := by
    rw [c,e,← add_div]; ring
  have hd : 1 + W.c + W.e = (1 + W.S.x - W.x - W.S.z)/(1-W.x) := by
    rw [add_assoc,he]; field_simp; ring
  have hq : 1 + W.q t = (1-t)/(1-W.x) := by unfold q; field_simp; ring
  rw [inc,hd,he,hq,c,u,Scale.B]
  field_simp [hm.ne']
  ring

theorem increases (ht : t < W.x) :
    inc W.c W.e (W.q t) * (1-W.u) < (W.S.p-1)/(1-t) := by
  rw [W.increment ht]
  apply div_lt_div_of_pos_right _ (sub_pos.mpr (ht.trans W.xu))
  exact lt_trans (div_lt_div_of_pos_left W.S.Bpos W.S.Dpos
    (show W.S.D < _ by unfold Scale.D; linarith only [W.xy])) W.pos.square_price.1

end Window
end
end SPR.N9.Split

