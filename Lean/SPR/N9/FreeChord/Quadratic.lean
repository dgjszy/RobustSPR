import SPR.N9.FreeHead.Shift

/-!
# Reading the terminal marks in reciprocal coordinates
-/

noncomputable section
namespace SPR.N9.FreeChord

/-- The ordinary and reversed versions of the same quadratic, with the
origin at the fifth contact and distances measured in units of n − v. -/
def direct (g D J X : ℝ) := g * (X - D) * (X - J)
def rev (g D J S : ℝ) := g * (1 - D * S) * (1 - J * S)

theorem rev_eq {g D J S P : ℝ} (hp : S * P = 1) :
    rev g D J S = S ^ 2 * direct g D J P := by
  unfold rev direct
  rw [← hp, sq]
  ring

/-- No sign assumption on the linear coefficient or the two roots. -/
theorem interpolate (g D J X T S : ℝ) :
    (S - T) * (direct g D J X - direct g D J 0 * (1 - S * X) * (1 - T * X)) =
      X * ((1 - T * X) * rev g D J S - (1 - S * X) * rev g D J T) := by
  unfold rev direct
  ring

/-- A secant of the normalized ratio φ. The slope d may be negative. -/
structure Chord where
  S : ℝ
  T : ℝ
  L : ℝ
  C : ℝ
  d : ℝ
  tp : 0 < T
  ts : T < S
  so : S < 1
  lo : 1 < L
  cp : 0 < C
  co : C < 1
  ratio : 0 < 1 - d * (S - T)

namespace Chord
variable (F : Chord)
def weight (u : ℝ) := (F.L - u) * (1 - F.C * u)
def quote (X : ℝ) :=
  (F.weight F.T / (1 - F.T * X) - F.weight F.S * (1 - F.d * (F.S - F.T)) / (1 - F.S * X)) / (F.S - F.T)
def offset := 1 + F.d * (F.L - F.S)
def pivot := (1 - F.C * F.S) * F.offset + F.C * (F.L - F.T)
def bend := (F.L - F.S) * (1 - F.C * F.S) * (1 - F.d * (F.S - F.T))

theorem sp : 0 < F.S := F.tp.trans F.ts
theorem to_one : F.T < 1 := F.ts.trans F.so
theorem bend_pos : 0 < F.bend :=
  mul_pos (mul_pos (sub_pos.mpr (F.so.trans F.lo))
    (sub_pos.mpr ((mul_lt_of_lt_one_right F.cp F.so).trans F.co))) F.ratio
end Chord


end SPR.N9.FreeChord
end
