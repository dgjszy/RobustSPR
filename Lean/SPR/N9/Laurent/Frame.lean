import SPR.N9.Spur.Window
import SPR.N9.Spur.Radius
import SPR.N9.Spur.Companion
import SPR.N9.Spur.Actual
import SPR.N8.Tail56.Catalogue

/-!
# The shifted frame for both nonic readings of the fifth and sixth cells
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

/-- The two physical widths retain their coefficient signs after translation.
The earlier origins are kept to distinguish a double root from a pole. -/
structure Frame where
  B : Data
  I : Interp B
  P : Project I
  R : Coordinates P
  real : Recenter B
  touch : Touch B false

namespace Frame

variable (F : Frame)

def A : Layout :=
  ⟨F.B.τ + F.I.ρ,
    F.B.r + F.I.ρ,
    F.B.a + F.I.ρ,
    F.B.c + F.I.ρ,
    F.B.s + F.I.ρ,
    F.B.u + F.I.ρ,
    F.B.v + F.I.ρ,
    F.B.d + F.I.ρ,
    F.B.x + F.I.ρ,
    F.B.y + F.I.ρ,
    F.B.h + F.I.ρ,
    F.B.j + F.I.ρ,
    F.B.p + F.I.ρ,
    F.B.l + F.I.ρ,
    F.B.m + F.I.ρ,add_pos F.B.τp F.I.rp,
    add_lt_add_left F.B.τr _,
    add_lt_add_left F.B.ra _,
    add_lt_add_left F.B.ac _,
    add_lt_add_left F.B.cs _,
    add_lt_add_left F.B.su _,
    add_lt_add_left F.B.uv _,
    add_lt_add_left F.B.vd _,
    add_lt_add_left F.B.dx _,
    add_lt_add_left F.B.xy _,
    add_lt_add_left F.B.yh _,
    add_lt_add_left F.B.hj _,
    add_lt_add_left F.B.jp _,
    add_lt_add_left F.B.pl _,
    add_lt_add_left F.B.hm _,
    add_lt_add_left F.B.mp _⟩

def β := F.I.β + F.I.ρ
def o := F.I.Ω + F.I.ρ
def E := taylor (-F.I.ρ) F.B.E
def D := taylor (-F.I.ρ) F.B.D
def M := F.B.L.m + F.I.ρ
def q := F.B.L.val (-F.I.ρ)
def L := quad F.M F.q

theorem ew : Width F.E := (F.real _ F.I.re).1
theorem dw : Width F.D := (F.real _ F.I.re).2
theorem hm : 0 < F.B.H.eval F.B.m := F.touch.2.1
theorem mj : F.B.m < F.B.j := F.touch.1
theorem left : F.B.S F.B.L F.B.m + F.B.δ * F.B.X F.B.m * F.B.E.eval F.B.m = 0 :=
  F.touch.2.2
theorem bu : F.β < F.A.u := add_lt_add_left F.I.bu _
theorem yo : F.A.y < F.o := add_lt_add_left F.I.yo _
theorem op : F.o < F.A.p := add_lt_add_left F.I.op _
theorem op' : 0 < F.o := F.A.ypos.trans F.yo
theorem bp : 0 < F.β := add_pos F.I.bp F.I.rp

theorem Leq (t : ℝ) : F.L t = F.B.L.val (t - F.I.ρ) := by
  unfold L M q Pair.val quad
  ring

theorem evalE (t : ℝ) : F.E.eval t = F.B.E.eval (t - F.I.ρ) := by
  rw [E,taylor_eval,sub_eq_add_neg]
theorem evalD (t : ℝ) : F.D.eval t = F.B.D.eval (t - F.I.ρ) := by
  rw [D,taylor_eval,sub_eq_add_neg]

end Frame

end
end SPR.N9.Laurent

