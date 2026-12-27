import SPR.N8.Data33.Scene
import SPR.N8.Grid33.Head

/-!
# The physical frame and the shared scaling factor
-/

namespace SPR.N8.Source33

noncomputable section

open Polynomial General General.RadiusBound Five

open Data33 Grid33

variable {K : Box 8} {u : Shift.Run K} (T : Roots u) (g : u.Grid)


/-- Ratio for rescaling both physical odd axes by one positive number. -/
def scale (u : Shift.Run K) : ℝ := -u.Q.coeff 3 / u.top

theorem scale_pos (hc : pair u.cuts) : 0 < scale u := by
  obtain ⟨S⟩ := roots hc
  exact div_pos S.odd.1 (ends hc).2

/-- Keep the unshifted physical coordinates of the limiting grid. -/
def frame : Frame where
  z := g.x 0
  a := g.x 1
  b := g.x 2
  w := g.x 3
  v := g.x 4
  x := g.x 5
  y := g.x 6
  p := g.x 7
  q := g.x 8
  ρ := T.ρ
  η := T.η
  ξ := T.ξ
  π := T.π
  i := T.i
  A := T.A
  k := T.k
  Y := T.Y
  γ := T.γ
  n := T.n
  N := T.N
  δ := T.δ
  O := T.O
  r := T.r
  s := T.s
  h := T.h
  l := T.l
  c := T.c
  d := T.d
  j := T.j
  g := scale u * (-(u.H false).coeff 3)
  G := scale u * (-(u.H true).coeff 3)

theorem order (hc : pair u.cuts) : Data33.Order (frame T g) := by
  have R := rows g hc
  have H := T.head hc R
  have C := T.chain hc R
  exact ⟨g.nonneg _,H.zr,H.ra,H.ar,T.re,T.ex,T.xp,T.pi,T.rc,T.cp,H.cs,T.ξs,H.bs,
    g.ordered (show (1 : Fin 9) < 2 by decide),C.sw,C.wi,T.iA,C.Av,C.vd,C.dx,C.xk,
    T.kY,T.Yg,T.gn,C.ny,C.yj,C.jp,C.pN,T.Nd,C.dq,C.ql,T.kh,T.hn,T.dO⟩

theorem minus (t : ℝ) : (frame T g).minus t = scale u * (u.H false).eval t := by
  rw [T.atMinus.2]
  exact mul_assoc _ _ _

theorem plus (t : ℝ) : (frame T g).plus t = scale u * (u.H true).eval t := by
  rw [T.atPlus.2]
  exact mul_assoc _ _ _

theorem evenWidth (t : ℝ) : u.ΔE.eval t = (frame T g).E t := by
  rw [Shift.Run.ΔE,eval_sub,T.atUpper,T.atLower,neg_mul,neg_mul,neg_mul,sub_neg_eq_add,
    mul_assoc t,mul_assoc t]
  rfl

theorem oddWidth (t : ℝ) : scale u * u.ΔH.eval t = (frame T g).D t := by
  rw [Frame.D,minus,plus,Shift.Run.ΔH,eval_sub,mul_sub]

theorem even : Width (frame T g).E := by
  refine ⟨fun t ht => ?_,u.ΔE,u.widths.1,fun i => (u.widths.2.2.1 i).1,evenWidth T g⟩
  rw [← evenWidth]
  exact (u.widths.2.2.2 t ht).1

theorem odd (hc : pair u.cuts) : Width (frame T g).D := by
  refine ⟨fun t ht => ?_,C (scale u) * u.ΔH,(natDegree_C_mul_le ..).trans u.widths.2.1,
    fun i => ?_,fun t => ?_⟩
  · rw [← oddWidth]
    exact mul_pos (scale_pos hc) (u.widths.2.2.2 t ht).2
  · rw [coeff_C_mul]
    exact mul_nonneg (scale_pos hc).le (u.widths.2.2.1 i).2
  · rw [eval_mul,eval_C,oddWidth]

end
end SPR.N8.Source33
