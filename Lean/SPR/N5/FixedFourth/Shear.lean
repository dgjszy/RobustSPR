import SPR.N5.FixedFourth.Domain

/-!
# The actual two contacts give all transformed bounds

The factor b is the reciprocal of the odd amplitude used in the notes.
The nonnegative gain J can vanish, corresponding to c = x.
-/

namespace SPR.N5.FixedFourth

noncomputable section

/-- Two contacts and an unrestricted central gap. -/
structure Ends where
  p : ℝ
  c : ℝ
  x : ℝ
  z : ℝ
  q : ℝ
  B : ℝ
  hp : 0 < p
  pl : p < 1
  hc : 1 < c
  cx : c ≤ x
  prod : p * z ≤ x
  even : 1 + x < p + z
  hb : 1 ≤ B
  odd : B * (c + z) ≤ 1 + q
  tail : q ≤ B * c * z

namespace Ends

variable (A : Ends)

def J := (A.x - A.c) / (A.c - A.p)
def b := (1 + A.J) / A.B

theorem x1 : 1 < A.x := A.hc.trans_le A.cx

theorem gain : 0 ≤ A.J :=
  div_nonneg (sub_nonneg.mpr A.cx) (sub_nonneg.mpr (A.pl.trans A.hc).le)

theorem line : A.J * (A.c - A.p) = A.x - A.c :=
  div_mul_cancel₀ _ (sub_pos.mpr (A.pl.trans A.hc)).ne'

theorem Bpos : 0 < A.B := zero_lt_one.trans_le A.hb
theorem bpos : 0 < A.b := div_pos (by linarith only [A.gain]) A.Bpos

theorem b_eq : A.b * A.B = 1 + A.J := div_mul_cancel₀ _ A.Bpos.ne'

theorem b_le : A.b ≤ 1 + A.J := by
  linarith only [A.b_eq, mul_le_mul_of_nonneg_left A.hb A.bpos.le]

theorem small : A.b * A.q - A.J * A.x ≤ A.x * A.z := by
  have h₁ := mul_le_mul_of_nonneg_left A.tail A.bpos.le
  have h₂ := congrArg (fun u : ℝ ↦ u * A.c * A.z) A.b_eq
  have h₃ := congrArg (fun u : ℝ ↦ u * A.z) A.line
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left A.prod A.gain]

theorem widths :
    A.J * (A.p + A.z - 1 - A.x) ≤ A.b * A.q - A.J * A.x + (A.b - A.J) - A.x - A.z := by
  have h₁ := mul_le_mul_of_nonneg_left A.odd A.bpos.le
  have h₂ := congrArg (fun u : ℝ ↦ u * (A.c + A.z)) A.b_eq
  linarith only [h₁, h₂, A.line]

theorem scale : (1 - A.p) * (1 - (A.b - A.J)) ≤ A.x - A.p := by
  linarith only [A.line, mul_pos (sub_pos.mpr A.pl) A.bpos,
    mul_pos (sub_pos.mpr A.hc) (add_pos_of_pos_of_nonneg zero_lt_one A.gain)]

/-- Input of the virtual three-contact calculation. -/
def band : Band where
  p := A.p
  x := A.x
  z := A.z
  j := A.b - A.J
  m := A.b * A.q - A.J * A.x
  J := A.J
  hp := A.hp
  pl := A.pl
  hx := A.x1
  xz := by linarith only [A.pl, A.even]
  prod := A.prod
  room := A.even
  gain := A.gain
  base := by linarith only [A.bpos]
  jl := by linarith only [A.b_le]
  cap := A.small
  order := A.widths
  scale := A.scale

end Ends
end
end SPR.N5.FixedFourth
