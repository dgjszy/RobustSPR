import SPR.N8.Grid33.EvenSigns
import SPR.N8.Grid33.OddSigns

/-!
# Four even and three odd weak roots, all on the same translated axes
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


variable {K : Box 8}

/-- The initial brackets do not choose a relative order between
the second weak even root and π, or between h and Y. -/
structure Roots (u : Shift.Run K) extends Physical u where
  r : ℝ
  s : ℝ
  h : ℝ
  l : ℝ
  c : ℝ
  d : ℝ
  j : ℝ
  rpos : 0 < r
  rη : r < η
  ξs : ξ < s
  sA : s < A
  kh : k < h
  hn : h < n
  Nl : N < l
  rc : ρ < c
  cp : c < π
  id : i < d
  dY : d < Y
  gj : γ < j
  jd : j < δ
  pr : u.P.eval r = 0
  ps : u.P.eval s = 0
  ph : u.P.eval h = 0
  pl : u.P.eval l = 0
  qc : u.Q.eval c = 0
  qd : u.Q.eval d = 0
  qj : u.Q.eval j = 0

variable {u : Shift.Run K}

theorem roots (hc : pair u.cuts) : Nonempty (Roots u) := by
  obtain ⟨T⟩ := physical u
  obtain ⟨r,s,h,l,hr,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := T.evenRoots hc
  obtain ⟨c,d,j,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉⟩ := T.oddRoots
  exact ⟨⟨T,r,s,h,l,c,d,j,hr,h₁,h₂,h₃,h₄,h₅,h₆,
    c₁,c₂,c₃,c₄,c₅,c₆,h₇,h₈,h₉,h₁₀,c₇,c₈,c₉⟩⟩

namespace Roots

variable (T : Roots u)

theorem rs : T.r < T.s := T.rη.trans (T.ex.trans T.ξs)
theorem sh : T.s < T.h := T.sA.trans (T.Ak.trans T.kh)
theorem hl : T.h < T.l := T.hn.trans (T.nN.trans T.Nl)
theorem ci : T.c < T.i := T.cp.trans T.pi
theorem cd : T.c < T.d := T.ci.trans T.id
theorem dj : T.d < T.j := T.dY.trans (T.Yg.trans T.gj)
theorem cpos : 0 < T.c := T.rp.trans T.rc

theorem even (t : ℝ) : u.P.eval t =
    u.top * ((T.r-t)*(T.s-t)*(T.h-t)*(T.l-t)) :=
  quartic (evenForm u) T.pr T.ps T.ph T.pl T.rs T.sh T.hl t

theorem odd : 0 < -u.Q.coeff 3 ∧ ∀ t, u.Q.eval t =
    -u.Q.coeff 3 * ((T.c-t)*(T.d-t)*(T.j-t)) :=
  cubic (oddForm u) u.Q_zero T.qc T.qd T.qj T.cpos T.cd T.dj

theorem Pc : u.P.eval T.c < 0 := by
  apply leftNeg (strictQ u (e := false) T.cpos T.qc)
  change u.A.eval T.c < 0
  rw [T.atLower]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos T.cpos) (sub_pos.mpr T.ci))
    (sub_pos.mpr (T.ci.trans T.iY))) (sub_pos.mpr (T.ci.trans (T.iY.trans T.YO)))

end Roots

end
end SPR.N8.Grid33
