import SPR.N9.Split.Shifted

/-!
# Normalize only the fixed-side frequency unit
-/

namespace SPR.N9.Pencil

noncomputable section

open Split

/-- Coordinates on the fixed side, divided by its second lower even root.
All four positions and all three weak roots occur in one frame. -/
structure Frame where
  S : Scale
  good : S.Positive
  fixed : S.e₀ = 0
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  c : ℝ
  s : ℝ
  η : ℝ
  ξ : ℝ
  aa : S.L.a < a
  ar : a < r
  rb : r < b
  br : b < S.L.r
  re : S.L.r < η
  ex : η < ξ
  xp : ξ < S.L.s
  pu : S.L.s < u
  us : u < s
  sv : s < v
  last : v < 1
  bc : b < c
  cu : c < u

namespace Frame

variable (F : Frame)

abbrev α := F.S.L.a
abbrev ρ := F.S.L.r
abbrev π := F.S.L.s

theorem ap : 0 < F.a := F.S.L.nonneg.trans_lt F.aa
theorem ab : F.a < F.b := F.ar.trans F.rb
theorem bp : 0 < F.b := F.ap.trans F.ab
theorem bx : F.b < F.π := F.br.trans F.S.L.rs
theorem bu : F.b < F.u := F.bx.trans F.pu
theorem up : 0 < F.u := F.bp.trans F.bu
theorem uv : F.u < F.v := F.us.trans F.sv
theorem ui : F.u < 1 := F.uv.trans F.last
theorem bi : F.b < 1 := F.bu.trans F.ui
theorem rel : F.S.p * (F.ρ * F.π) = F.α := sub_eq_zero.mp F.fixed

def eps (t : ℝ) :=
  (1-F.S.x*t)*(1-F.S.w*t)/((1-F.S.y*t)*(1-F.S.z*t))

def A := F.a*(F.η-F.a)/(F.a-F.α)
def B := F.b*(1-F.b)*(F.η-F.b)*F.eps F.b / (F.S.p*(F.ρ-F.b)*(F.π-F.b))
def U := F.u*(1-F.u)*(F.u-F.ξ)*F.eps F.u / (F.S.p*(F.u-F.ρ)*(F.u-F.π))
def V := F.v*(F.v-F.ξ)/(F.v-F.α)

/-- Compare before applying any change of variable. Only Q is shared
between the rows, so any common lower bound on the four prices works. -/
structure Reads (Q : ℝ) : Prop where
  pos : 0 < Q
  a : Q * F.A * (F.c-F.a) ≤ (F.r-F.a)*(F.s-F.a)
  b : Q * F.B * (F.c-F.b) ≤ (F.b-F.r)*(F.s-F.b)
  u : Q * F.U * (F.u-F.c) ≤ (F.u-F.r)*(F.s-F.u)
  v : Q * F.V * (F.v-F.c) ≤ (F.v-F.r)*(F.v-F.s)

end Frame

/-- A pole indexed by reciprocal coordinate. Zero includes the identity map. -/
structure Move extends Frame where
  t : ℝ
  nonneg : 0 ≤ t
  cap : t ≤ S.y

namespace Move

variable (M : Move) {x y : ℝ}

def m (x : ℝ) := 1-x*M.t
def hat (x : ℝ) := x / M.m x

theorem lt : M.t < 1 := M.cap.trans_lt M.S.yu

theorem mp (hx : x ≤ 1) : 0 < M.m x :=
  sub_pos.mpr ((mul_le_of_le_one_left M.nonneg hx).trans_lt M.lt)

theorem hp (hx : 0 < x) (hu : x ≤ 1) : 0 < M.hat x := div_pos hx (M.mp hu)

theorem diff (hx : x ≤ 1) (hy : y ≤ 1) :
    M.hat y - M.hat x = (y-x)/(M.m y * M.m x) := by
  rw [hat,hat,div_sub_div _ _ (M.mp hy).ne' (M.mp hx).ne']
  congr 1
  unfold m
  ring

theorem mono (h : x < y) (hy : y ≤ 1) : M.hat x < M.hat y := by
  apply sub_pos.mp
  rw [M.diff (h.le.trans hy) hy]
  exact div_pos (sub_pos.mpr h) (mul_pos (M.mp hy) (M.mp (h.le.trans hy)))

abbrev p := M.S.price M.t

theorem ppos : 1 ≤ M.p := by
  refine le_trans (le_add_of_nonneg_right ?_) (M.good.shift M.nonneg M.lt)
  exact div_nonneg (sub_nonneg.mpr M.good.p1.le) (sub_nonneg.mpr M.lt.le)

theorem p0 : 0 < M.p := zero_lt_one.trans_le M.ppos

theorem mi : M.m 1 = 1-M.t := by rw [m,one_mul]

theorem price : M.p = M.S.p * M.m M.ρ * M.m M.π / (M.m M.α * M.m 1) := by
  rw [M.mi]
  rfl

end Move
end
end SPR.N9.Pencil

