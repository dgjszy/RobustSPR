import SPR.N9.Summit.Down

/-!
# Assemble the provisional data from the actual slope
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin
namespace Scene
variable (U : Scene)

theorem sum (x y : ℝ) : x - 1 + (1 - y) = x - y := by ring

def band : Descent where
  a := 1 - U.P.D
  t := 1 - U.P.F
  b := 1 - U.P.B
  u := 1 - U.P.G
  h := 1 - U.P.H
  k := U.k
  μ := U.μ
  s := U.P.σ - 1
  c := U.P.C - 1
  ap := sub_pos.mpr U.P.d1
  at' := sub_lt_sub_left U.P.fd _
  tb := sub_lt_sub_left U.P.bf _
  bu := sub_lt_sub_left U.P.gb _
  uh := sub_lt_sub_left U.P.hg _
  h1 := sub_lt_self _ U.P.hp
  kp := U.kp
  k1 := U.k1
  mp := U.mp
  m1 := U.m1
  sz := (sub_pos.mpr U.P.s1).le
  sc := sub_lt_sub_right U.sc _
  dec := by
    have h := U.descending
    rw [U.fee_eq U.P.gp (U.gf.trans U.P.fd),U.fee_eq U.P.fp U.P.fd,
      ← mul_div_assoc,← mul_div_assoc,
      div_lt_div_iff₀ (sub_pos.mpr (U.P.g1.trans U.P.s1))
        (sub_pos.mpr (U.P.f1.trans U.P.s1))] at h
    simp only [sum]
    apply lt_of_mul_lt_mul_left _ U.kp.le
    linarith only [h]

theorem root :
    U.P.E - 1 - (U.P.X - 1) <
      (1 + 2 * (U.P.E - 1) + (U.P.X - 1) * (U.P.E - 1)) * (1 - U.P.B) := by
  have h := U.inv
  have hx := one_pos.trans U.P.x1
  have he := one_pos.trans U.P.e1
  have hb := U.P.bp
  field_simp at h
  linarith only [h]

def pre (hh : 1 / 2 < 1 - U.P.H) : Source where
  a := U.band.a
  b := U.band.b
  h := U.band.h
  k := U.k
  μ := U.μ
  p := U.P.X - 1
  q := U.P.E - 1
  c := U.band.c
  z := U.z
  ap := U.band.ap
  ab := U.band.at'.trans U.band.tb
  bh := U.band.bh
  h1 := U.band.h1
  kp := U.kp
  k1 := U.k1
  mp := U.mp
  m1 := U.m1
  pp := sub_pos.mpr U.P.x1
  pq := sub_lt_sub_right U.P.xe _
  cp := U.cp
  zz := U.nonneg
  high := hh
  root := U.root
  down := U.band.lower U.nonneg U.bound

theorem gain (hh : 1 / 2 < 1 - U.P.H) : (U.pre hh).G = U.P.Q := by
  have hp := one_pos.trans U.P.e1
  simp only [Source.G,Source.I,Source.J,pre,Panel.Q,Floor.Source.rate]
  rw [show 1 + (U.P.E - 1) = U.P.E by ring]
  field_simp
  ring

end Scene
end
end SPR.N9.Summit
