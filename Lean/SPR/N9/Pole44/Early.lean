import SPR.N9.Pole44.Values

/-!
# True values on the first chord and before the odd window
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

theorem P_four : Middle.Four C.P C.r C.s C.h C.l := by
  have hr := C.rc.trans (C.cw.trans C.ws)
  have hs := C.sd.trans C.dh
  have hh := C.hj.trans (C.jp.trans C.pl)
  refine ⟨(natDegree_taylor _ _).trans_le C.ok.hi,hr,hs,hh,?_,?_,?_,?_⟩
  all_goals rw [C.high]; simp [Five.Layout.X,fiveLayout]

theorem F_four : Middle.Four (C.F false) C.α C.i C.k C.n := by
  have hi := C.ατ.trans (C.τr.trans (C.ra.trans (C.aρ.trans
    (C.ρc.trans (C.cw.trans (C.wξ.trans (C.ξπ.trans C.πi)))))))
  have hk := C.iu.trans (C.uv.trans (C.vd.trans (C.dx.trans (C.xβ.trans C.βk))))
  have hn := C.kγ.trans (C.γj.trans (C.jδ.trans C.δn))
  refine ⟨(natDegree_taylor _ _).trans_le (C.ok.deg _ _),hi,hk,hn,?_,?_,?_,?_⟩
  all_goals simp [C.evalF0]

theorem F_zero : 0 < (C.F false).eval 0 := by
  rw [F,taylor_eval,zero_add]
  exact C.ok.first _ _ (C.ok.bands false true true false 0 0 (by decide))

theorem P_a : C.P.eval C.a < 0 := by
  rw [P,a,Origin.moved]
  exact C.two.sign true

theorem P_b : C.P.eval C.b < 0 := by
  rw [P,b,Origin.moved]
  exact C.twoH.sign true

theorem above : 0 < (C.F true).eval C.a := by
  rw [F,a,Origin.moved]
  exact C.ok.first _ _ (C.two.before _ _ _ (by decide) (by decide))

theorem below {x : ℝ} (h : C.ρ < x) (k : x < C.π) : (C.F true).eval x < 0 := by
  rw [F,taylor_eval]
  exact C.ok.second _ _ (sub_lt_iff_lt_add.mp h) (lt_sub_iff_add_lt.mp k)

theorem below_b : (C.F true).eval C.b < 0 :=
  C.below (C.ρη.trans C.ηb) (C.bc.trans (C.cw.trans (C.wξ.trans C.ξπ)))

theorem identity (t : ℝ) : (C.S true false).eval t + C.P.eval t * C.E.eval t =
    (C.S true true).eval t := by
  rw [C.read,C.read,C.high,C.evalE]
  ring

theorem lowRise {x : ℝ} (hx : C.a ≤ x) (he : (C.F true).eval x < 0) :
    (C.F false).eval x < (C.F false).eval C.a := by
  have hh : C.E.eval C.a ≤ C.E.eval x := (C.width true).mono (C.rp.trans C.ra).le hx
  rw [C.evalE,C.evalE] at hh
  linarith only [hh,he,C.above]
end Chart
end
end SPR.N9.Pole44
