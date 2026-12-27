import SPR.N9.Narrow.Close

/-!
# The same ten physical marks read from the double first contact
-/

namespace SPR.N9.Beam

noncomputable section


open SplitGain Normal

/-- The positive gain has been assigned to the side beginning with 113344. -/
structure View where
  L : Frame
  next : Pin L.D 1 true
  early : Pin L.D 5 false
  late : Pin L.D 5 true

namespace View

variable (P : View)

abbrev b := P.next.t
abbrev w := P.early.t
abbrev y := P.late.t

def p := (P.L.v - P.L.a) / (P.L.v - P.L.r)
def loc (x : ℝ) := (x - P.L.a) / (P.p * (x - P.L.r))
def inv (x : ℝ) := P.p * (x - P.L.r) / (x - P.L.a)
def O := P.p * P.L.r / P.L.a
def S := P.loc P.L.s
def U := P.loc P.L.u
def X := P.loc P.L.ξ
def C := P.loc P.L.c
def D := P.inv P.L.d
def K := P.inv P.L.B
def H := P.inv P.L.h
def ω := 1 - P.O
def α := (P.H - P.O) / P.ω
def lam := (1 - P.S) / P.S
def Z := P.C / P.S
def t := Real.sqrt (1 - P.Z)
def q := (P.S - P.X) / P.S
def R := (P.O * P.ω + (P.H - P.O) * (P.K - P.O)) / (P.O * P.ω ^ 2)

theorem ηb : P.L.η < P.b := P.next.after true false 0 (by decide) (by decide)
theorem ab : P.L.a < P.b := P.L.aη.trans P.ηb
theorem bc : P.b < P.L.c := P.next.right 2 (by decide) (by decide)
theorem bs : P.b < P.L.s := P.bc.trans P.L.cs
theorem bv : P.b < P.L.v := P.bs.trans P.L.sv
theorem bh : P.b < P.L.h := P.bv.trans P.L.vh
theorem hw : P.L.h < P.w := P.early.left 5 (by decide) (by decide)
theorem wy : P.w < P.y :=
  (P.early.before true false 2 (by decide) (by decide)).trans
    (P.late.after true false 2 (by decide) (by decide))
theorem yj : P.y < P.L.j := P.late.right 6 (by decide) (by decide)
theorem hγ : P.L.h < P.L.γ := P.hw.trans (P.early.before false true 2 (by decide) (by decide))
theorem av : P.L.a < P.L.v := P.L.au.trans P.L.uv
theorem vB : P.L.v < P.L.B := P.L.vf.trans P.L.fB
theorem dB : P.L.d < P.L.B := P.L.df.trans P.L.fB
theorem Bh : P.L.B < P.L.h := P.L.Bk.trans P.L.kh

theorem pp : 0 < P.p := div_pos (sub_pos.mpr P.av) (sub_pos.mpr P.L.rv)
theorem p1 : P.p < 1 := (div_lt_one (sub_pos.mpr P.L.rv)).mpr (sub_lt_sub_left P.L.ra _)
theorem Op : 0 < P.O := div_pos (mul_pos P.pp P.L.rp) P.L.ap
theorem Op' : P.O < P.p := (div_lt_iff₀ P.L.ap).mpr (mul_lt_mul_of_pos_left P.L.ra P.pp)
theorem ωp : 0 < P.ω := sub_pos.mpr (P.Op'.trans P.p1)
theorem ω1 : P.ω < 1 := sub_lt_self _ P.Op

end View

end
end SPR.N9.Beam

