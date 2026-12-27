import SPR.N8.Horizontal.Curves
import SPR.N8.Horizontal.EarlyBound

/-!
# Two projected quadratic factors with the sharp lower real part
-/

namespace SPR.N9.Prism

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal

/-- The second centre may be smaller than one. Its radius is strictly above one. -/
structure Images (F : Frame) where
  m : ℝ
  e : ℝ
  n : ℝ
  g : ℝ
  ep : 0 < e
  gp : 1 < g
  am : F.A ≤ m
  mt : m ≤ 1
  et : e ≤ 1
  inv : m*F.A ≤ e^2
  tn : F.B ≤ n
  ng : n ≤ g
  gh : F.s*g < F.h

namespace Images

variable {F : Frame} (C : Images F)

theorem pos : 0 < C.g := zero_lt_one.trans C.gp

/-- Replace the last conjugate pair by a square only in upper estimates. -/
def major : Horizontal.Residual F :=
  ⟨C.m,C.e,C.g,C.g,C.ep,C.pos,C.am,C.mt,C.et,C.inv,C.gp.le,le_rfl,C.gh⟩

abbrev N := C.major.N

theorem np : 0 < C.N := C.major.np
theorem nh : C.N < F.h := C.major.nh

def value (y z : ℝ) := F.pair y z*quadAt C.m C.e y (F.s*z)*quadAt C.n C.g y (F.s*z)

theorem ceiling {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    C.value y z ≤ F.ceiling y z := by
  refine le_trans ?_ (C.major.ceiling hy hz)
  have hs := F.sp
  have hm := F.AP.trans_le C.am
  have hp : 0 ≤ F.pair y z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left
  · change quadAt C.n C.g y (F.s*z) ≤ quadAt C.g C.g y (F.s*z)
    unfold quadAt
    linarith only [mul_le_mul_of_nonneg_right C.ng (mul_nonneg (mul_nonneg hy hs.le) hz)]
  unfold quadAt
  positivity

theorem value_head :
    Jet (C.value 1) 1 (2 * (F.s * C.m + F.s * C.n - F.u * F.k - F.v * F.k)) := by
  have ht := (((Jet.minus (F.u*F.k)).square.mul (Jet.minus (F.v*F.k)).square).mul
    (Jet.leading C.m C.e F.s)).mul (Jet.leading C.n C.g F.s)
  convert! ht using 1 <;> ring

theorem value_tail :
    Jet (fun x => C.value x 1) ((F.s * (F.u * F.v * F.k ^ 2 * C.N)) ^ 2)
      (2 * (C.m / (C.e ^ 2 * F.s) + C.n / (C.g ^ 2 * F.s) -
        1 / (F.u * F.k) - 1 / (F.v * F.k))) := by
  have ht := (((Jet.sub (mul_pos F.up F.kp).ne').square.mul
    (Jet.sub (mul_pos F.vp F.kp).ne').square).mul
    (Jet.trailing (m := C.m) C.ep F.sp)).mul (Jet.trailing (m := C.n) C.pos F.sp)
  unfold N major Residual.N
  convert! ht using 1 <;> ring

def diff := 1/(F.s*F.A)+1/(F.s*F.B)+1/F.f+1/F.h-
  (C.m / (C.e ^ 2 * F.s) + C.n / (C.g ^ 2 * F.s) - 1 / (F.u * F.k) - 1 / (F.v * F.k))

theorem boundary (hb :
    2 * (F.s ^ 2 * F.A * F.B * F.f * F.h) ^ 2 * C.diff ≤
      2 * (F.f + F.h + F.k * (1 + F.u * F.v)) * F.h * F.s ^ 5) :
    F.tangent C.N ≤ F.debit := by
  apply C.major.boundary
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hb
  have hg := C.pos
  have hs := F.sp
  have he := div_le_div_of_nonneg_right C.ng (show 0 ≤ C.g^2*F.s by positivity)
  unfold Residual.diff major diff
  dsimp only
  linarith only [he]

end Images

end
end SPR.N9.Prism

