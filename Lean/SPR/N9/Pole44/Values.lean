import SPR.N9.Pole44.Sheets

/-!
# All nine corners and their actual multiplicative scales
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

theorem at_τ : (C.S true false).eval C.τ = 0 := by
  rw [S,τ,Origin.moved]
  exact C.one.zero _ _ (by decide) (by decide)

theorem at_a : (C.S true true).eval C.a = 0 := by
  rw [S,a,Origin.moved]
  exact C.two.zero _ _ (by decide) (by decide)

theorem at_b : (C.S true true).eval C.b = 0 := by
  rw [S,b,Origin.moved]
  exact C.twoH.zero _ _ (by decide) (by decide)

theorem at_w : (C.S false true).eval C.w = 0 := by
  rw [S,w,Origin.moved]
  exact C.three.zero _ _ (by decide) (by decide)

theorem at_v : (C.S false false).eval C.v = 0 := by
  rw [S,v,Origin.moved]
  exact C.four.zero _ _ (by decide) (by decide)

theorem at_x : (C.S true false).eval C.x = 0 := by
  rw [S,x,Origin.moved]
  exact C.five.zero _ _ (by decide) (by decide)

theorem at_y : (C.S true false).eval C.y = 0 := by
  rw [S,y,Origin.moved]
  exact C.fiveH.zero _ _ (by decide) (by decide)

theorem at_m (h : C.row = 7) : (C.S false true).eval C.m = 0 := by
  rw [S,m,Origin.moved]
  exact C.penult.zero _ _ (by rw [h]; decide) (by rw [h]; decide)

theorem at_p : (C.S false true).eval C.p = 0 := by
  rw [S,p,Origin.moved]
  exact C.sevenH.zero _ _ (by decide) (by decide)

theorem evalF0 (t : ℝ) :
    (C.F false).eval t = C.lead true false * ((t-C.α)*(t-C.i)*(t-C.k)*(t-C.n)) := by
  rw [F,taylor_eval,C.ok.edge_eval]
  unfold lead α i k n
  ring

theorem evalF1 (t : ℝ) :
    (C.F true).eval t = C.lead true true * ((t-C.ρ)*(t-C.π)*(t-C.γ)*(t-C.δ)) := by
  rw [F,taylor_eval,C.ok.edge_eval]
  unfold lead ρ π γ δ
  ring

theorem evalJ0 (t : ℝ) :
    (C.J false).eval t = C.lead false false * ((t-C.ε)*(t-C.ξ)*(t-C.u)*(t-C.N)) := by
  rw [J,taylor_eval,C.ok.edge_eval]
  unfold lead ε ξ u N
  ring

theorem evalJ1 (t : ℝ) :
    (C.J true).eval t = C.lead false true * (t*(t-C.η)*(t-C.β)*(t-C.ν)) := by
  rw [J,taylor_eval,C.ok.edge_eval]
  unfold lead η β ν zero
  ring

theorem lowerFactor :
    ∃ L : SPR.N8.Twin.Pair, ∀ t, (C.S true false).eval t =
      C.scale false * C.fiveLayout.S L t := by
  have ht := C.top true false
  obtain ⟨L,hL⟩ := Five.factorS C.fiveLayout (C.ray false) (C.sheet true false).degree
    (ht.trans_gt (C.sp false)) C.at_τ C.at_x C.at_y
  exact ⟨L,fun t => (hL t).trans (by rw [ht])⟩
end Chart
end
end SPR.N9.Pole44
