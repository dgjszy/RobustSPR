import SPR.N9.RatioCost.LowerRate

/-!
# A single set of normalized charges with no endpoint choice
-/
namespace SPR.N9.RatioCost
noncomputable section

open Floor.Source (rate)

/-- The normalized positions. F,G are the true two central contacts. V is still
the actual fourth contact, strictly between D and one. -/
structure Panel where
  H : ℝ
  G : ℝ
  B : ℝ
  F : ℝ
  D : ℝ
  V : ℝ
  σ : ℝ
  X : ℝ
  U : ℝ
  C : ℝ
  b : ℝ
  E : ℝ
  δ : ℝ
  β : ℝ
  hp : 0 < H
  hg : H < G
  gb : G < B
  bf : B < F
  fd : F < D
  dv : D < V
  v1 : V < 1
  s1 : 1 < σ
  sx : σ < X
  xu : X < U
  uc : U < C
  cb : C < b
  be : b < E
  dp : 0 < δ
  db : δ < β

namespace Panel
variable (P : Panel)

def Q := rate P.X P.E
def charge := fee P.B P.H P.δ P.X P.E P.V

/-- (1642) together with inverse and first comparisons on the very same coordinates. -/
structure Paid : Prop where
  inv : 1 / P.X - 1 / P.E < 1 / P.B - 1
  first : 1 - P.D < (1 - P.B) * (1 - P.H)
  second : (P.b - P.σ) * (P.b - P.X) * (P.b + P.β) * (P.b - P.H) ^ 2 <
    (P.b + P.δ) * (P.b - P.C) * (P.b - P.D) * P.b * (P.b - P.B)
  third : (P.U - P.σ) * (P.U + P.β) * (P.U - P.H) ^ 2 * (P.E - P.U) * P.Q <
    (P.U + P.δ) * (P.C - P.U) * (P.U - P.D) * P.U * (P.U - 1)
  fourth : (P.σ - P.V) * P.charge * P.Q * (1 + P.β) * (1 - P.H) * (1 - P.B) <
    (P.C - P.V) * (P.X - P.V) * (1 + P.δ) * (1 - P.D)

theorem gp : 0 < P.G := P.hp.trans P.hg
theorem bp : 0 < P.B := P.gp.trans P.gb
theorem fp : 0 < P.F := P.bp.trans P.bf
theorem df : 0 < P.D := P.fp.trans P.fd
theorem vp : 0 < P.V := P.df.trans P.dv
theorem d1 : P.D < 1 := P.dv.trans P.v1
theorem f1 : P.F < 1 := P.fd.trans P.d1
theorem b1 : P.B < 1 := P.bf.trans P.f1
theorem g1 : P.G < 1 := P.gb.trans P.b1
theorem h1 : P.H < 1 := P.hg.trans P.g1
theorem x1 : 1 < P.X := P.s1.trans P.sx
theorem u1 : 1 < P.U := P.x1.trans P.xu
theorem c1 : 1 < P.C := P.u1.trans P.uc
theorem e1 : 1 < P.E := P.c1.trans (P.cb.trans P.be)
theorem xe : P.X < P.E := P.xu.trans (P.uc.trans (P.cb.trans P.be))
theorem Qp : 0 < P.Q := by
  have he := one_pos.trans P.e1
  rw [Q,Floor.Source.rate,add_sub_assoc]
  exact div_pos (add_pos (one_pos.trans P.x1)
    (sub_pos.mpr ((div_lt_one he).mpr P.xe))) he
end Panel

end
end SPR.N9.RatioCost
