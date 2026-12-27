import SPR.N8.Stack.Mean
import SPR.N8.Stack.Screen

/-!
# The four independent coordinates and all physical lengths
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def D₀ := B.H+B.X+B.F+B.V
def area := (B.X+B.F)*(B.X+B.V)
def k := Real.sqrt (B.H*B.X/(B.F*B.V))

theorem kp : 0 < B.k :=
  Real.sqrt_pos.mpr (div_pos (mul_pos B.Hp B.Xp) (mul_pos B.fp B.vp))

theorem ks : B.k ^ 2 = B.H * B.X / (B.F * B.V) :=
  Real.sq_sqrt (div_pos (mul_pos B.Hp B.Xp) (mul_pos B.fp B.vp)).le

theorem kt : B.k < 1 := by
  have h := B.ks.trans_lt ((div_lt_one (mul_pos B.fp B.vp)).mpr B.sep)
  nlinarith only [h]

theorem Dp : 0 < B.D₀ := add_pos (add_pos (add_pos B.Hp B.Xp) B.fp) B.vp
theorem area_pos : 0 < B.area := mul_pos (add_pos B.Xp B.fp) (add_pos B.Xp B.vp)

theorem area_small : B.X * B.D₀ < B.area := by
  unfold D₀ area
  linarith only [B.sep]

theorem reach (h : starts A.toLayout B.G) : B.area < (B.J - B.H) * B.D₀ := by
  have h₀ : B.area < (A.N-B.G)*(B.G-A.h+B.D₀) := by
    unfold starts at h
    unfold area D₀ H X F V
    convert h using 1 <;> ring
  have hg := sub_pos.mpr B.hG
  have hj : A.N ≤ B.top := B.nl.trans B.lt'
  have h₁ : A.N-B.G < B.D₀ ∨ B.D₀ ≤ A.N-B.G := lt_or_ge _ _
  have hh : B.area < (A.N-A.h)*B.D₀ := by
    rcases h₁ with hl|hl
    · linarith only [h₀,mul_pos hg (sub_pos.mpr hl)]
    · have ha : B.X+B.F < A.N-A.h := by
        unfold D₀ at hl
        linarith only [hl,hg,B.Hp,B.vp]
      have hb : B.X+B.V ≤ B.D₀ := by unfold D₀; linarith only [B.Hp,B.fp]
      exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg ha hb (add_pos B.Xp B.vp)
        (sub_pos.mpr A.hN).le
  refine hh.trans_le (mul_le_mul_of_nonneg_right ?_ B.Dp.le)
  unfold J H
  linarith only [hj]

theorem farJ (bound : B.area < (B.J - B.H) * B.D₀) : B.H < B.J - B.X := by
  have he := lt_of_mul_lt_mul_right (B.area_small.trans bound) B.Dp.le
  linarith only [he]

/-- The tested lengths I, G, W are measured in units of F. -/
def frame : Scale where
  a := B.a
  k := B.k
  s := B.X/B.H
  d := B.H/(B.J-B.X)
  A := B.α
  I := B.I/B.F
  G := (B.γ-A.d)/B.F
  W := B.W/B.F
  ap := B.ap
  kp := B.kp
  sp := div_pos B.Xp B.Hp
  dp := div_pos B.Hp (sub_pos.mpr B.xj')
  at' := B.at'
  kt := B.kt
  st := (div_lt_one B.Hp).mpr B.xH
  top := by
    have hp := B.Hp
    have hm := sub_pos.mpr B.xj'
    field_simp
    linarith only [B.hj']
  Ap := B.αp
  Ip := div_pos (B.vp.trans B.vi) B.fp
  It := (div_lt_one B.fp).mpr B.iF

end Model

end
end SPR.N8.Stack
