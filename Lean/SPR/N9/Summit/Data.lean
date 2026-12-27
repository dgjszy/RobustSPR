import SPR.N9.Summit.Positive
import SPR.N9.Projection.Ridge

/-!
# Place the three early tests on the common distance chart
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin
namespace Scene
variable (U : Scene)

/-- The fourth cost and the projected branch do not inspect the auxiliary t.
Use the midpoint of a,b to witness its allowed range. -/
def data (hh : 1 / 2 < 1 - U.P.H) : Plane.Data where
  h := 1 - U.P.H
  b := 1 - U.P.B
  t := (1 - U.P.D + (1 - U.P.B)) / 2
  a := 1 - U.P.D
  r := 1 - U.P.V
  z := U.z
  p := U.P.X - 1
  u := U.P.U - 1
  c := U.P.C - 1
  v := U.P.b - 1
  q := U.P.E - 1
  μ := U.μ
  k := U.k
  rp := sub_pos.mpr U.P.v1
  ra := sub_lt_sub_left U.P.dv _
  ab := sub_lt_sub_left U.bd _
  at' := by linarith only [U.bd]
  bh := sub_lt_sub_left U.hb _
  th := by linarith only [U.hb,U.bd]
  h1 := sub_lt_self _ U.P.hp
  bt := by linarith only [U.bd]
  zp := (U.tests hh).positive
  zp' := U.bound.trans_lt (sub_lt_sub_right U.P.sx 1)
  pu := sub_lt_sub_right U.P.xu _
  uc := sub_lt_sub_right U.P.uc _
  cv := sub_lt_sub_right U.P.cb _
  vq := sub_lt_sub_right U.P.be _
  mp := U.mp
  m1 := U.m1
  kp := U.kp
  k1 := U.k1

variable (hh : 1 / 2 < 1 - U.P.H)
theorem G_eq : (U.data hh).G = U.P.Q := by
  have ht := one_pos.trans U.P.e1
  simp only [Plane.Data.G,Plane.Data.lam,data,Panel.Q,Floor.Source.rate,
    show ∀ x : ℝ, 1 + (x - 1) = x from fun x => by ring,sub_sub_sub_cancel_right]
  field_simp
  ring

theorem projected {d Z C : ℝ} (w : (U.data hh).Range d)
    (hz : 0 ≤ Z) (h : (U.data hh).Gap Z C) :
    (U.data hh).proj d * (C + (U.data hh).h) * (Z + (U.data hh).b) < C - Z := by
  let P := U.data hh
  have he : P.proj d * (P.c + P.h) * (P.z + P.b) < P.c - P.z :=
    (U.pre hh).angular w.mpos w.m1 w.low
  have ht := h.slope (add_nonneg hz P.hp.le) (add_pos_of_nonneg_of_pos hz P.bp)
  apply lt_of_mul_lt_mul_right _ (mul_pos (add_pos P.cp P.hp) (add_pos P.zp P.bp)).le
  have hc := hz.trans_lt h.pos
  have hv := mul_lt_mul_of_pos_right he
    (mul_pos (add_pos hc P.hp) (add_pos_of_nonneg_of_pos hz P.bp))
  change P.proj d * (C + P.h) * (Z + P.b) * _ < _
  change (P.c - P.z) * (C + P.h) * (Z + P.b) ≤ (C - Z) * (P.c + P.h) * (P.z + P.b) at ht
  linarith only [hv,ht]

end Scene
end
end SPR.N9.Summit
