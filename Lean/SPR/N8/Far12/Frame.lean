import SPR.N8.Near12.Exclude

/-!
# The second and third distance bands in common coordinates
-/

namespace SPR.N8.Head12

noncomputable section

/-- Table parameters for both remaining ranges. The half here is chosen
using 3u ≤ 2−q, independently of the choice in the near range. -/
structure Chart where
  long : Bool
  right : Bool
  y : ℝ
  E : ℝ
  z : ℝ
  w : ℝ

namespace Chart

variable (C : Chart)
def N := if C.long then 1 + C.y + C.E else 1 + C.y + 2 * C.E
def Q := if C.long then C.y else 1 + C.E
def V := if C.long then 2 + C.z else 1 + C.z
def v := if C.long then 1 else C.z
def L := C.V * C.Q
def I := C.N + C.L
def T := C.L + C.E
def U := 3 * C.N
def b := if C.right then C.U - (C.N + C.Q) * C.w else (2 * C.N - C.Q) * C.w
def X := C.U * C.I - C.b * C.Q
def H := if C.right then (C.U - C.b) * ((C.N - C.Q) * (C.T - C.Q) + C.Q * C.N)
    else C.b * (C.I * C.T - C.L * C.N)
def D := if C.right then C.N * C.X - (C.U - C.b) * (C.N - C.Q) * (C.N - C.E)
    else C.N * C.V * C.X - C.b * C.I * (C.N - C.E)
def G := C.H / C.D
def S := C.T * C.D + (C.N - C.E) * C.H
def col := C.b * C.Q * C.D + C.H * C.X
def B := C.I * C.S * (C.N + C.T - C.Q) + C.V * (C.N - C.Q) * (C.S - C.Q * C.D) * (C.N + C.T)
def J := C.I * (4 * C.N + 2 * C.L) * C.b * (C.U - C.b) * (C.U * C.S - C.b * C.Q * C.D) * C.B
def F := C.N * C.X * C.V * (C.N + C.T - C.Q) * (C.T + C.Q) * (4 * C.N + C.L)
def A := (C.T * C.U * C.D - C.col) * C.F
def debit := (C.U - C.b) * C.I * (C.S - C.Q * C.D) * (C.N + C.T) * C.X * C.V * (4 * C.N + C.L)
def A₁ := C.U * C.D * C.F - C.debit

/-- All scalings are positive, and the location of u determines the
choice of the available bound for G. -/
structure Fits (R : Frame) : Prop where
  y0 : 0 ≤ C.y
  E0 : 0 ≤ C.E
  z0 : 0 ≤ C.z
  z1 : C.long = false → C.z ≤ 1
  w0 : 0 ≤ C.w
  w1 : C.w ≤ 1
  Np : 0 < C.N
  qe : C.Q = C.N * R.q
  ee : C.E = C.N * R.e
  ve : C.V = R.V
  be : C.b = C.U * R.u
  side : C.right = false → 3 * R.u ≤ 2 - R.q

theorem checked {R : Frame} (h : C.Fits R) :
    0 ≤ C.U * C.S * (C.v * C.A + (1 - C.v) * C.A₁ * (C.T - C.Q)) - C.J * (C.T - C.Q) :=
  BandTables12.far_nonneg C.long C.right h.y0 h.E0 h.z0 h.z1 h.w0 h.w1

end Chart

end
end SPR.N8.Head12
