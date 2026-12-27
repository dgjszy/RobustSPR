import SPR.N9.Pole44.Order
import SPR.N8.Lower44.Harmonic

/-!
# Endpoint scales and the spectra before dividing any gain
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

def hi := (C.D.P true).coeff 4
def lo := (C.D.P false).coeff 3
def lead (e u : Bool) := (C.D.A e u).coeff 4
def scale (u : Bool) := C.hi * C.lead true u
def S (u v : Bool) := taylor C.zero (C.D.Q u v)
def E := taylor C.zero (C.D.W true)
def W := taylor C.zero (C.D.W false)
def P := taylor C.zero (C.D.P true)
def F (u : Bool) := taylor C.zero (C.D.A true u)
def J (u : Bool) := taylor C.zero (C.D.A false u)

theorem lp (e u : Bool) : 0 < C.lead e u := C.ok.top _ _
theorem hp : 0 < C.hi := C.ok.lead
theorem sp (u : Bool) : 0 < C.scale u := mul_pos C.hp (C.lp _ _)

theorem high (t : ℝ) : C.P.eval t = C.hi * C.fiveLayout.X t := by
  rw [P,taylor_eval,C.ok.hi_eval]
  change _ = C.hi * ((C.r-t)*(C.s-t)*(C.h-t)*(C.l-t))
  unfold hi r s h l
  ring

theorem low (t : ℝ) : (C.D.P false).eval (t+C.zero) =
    -(C.lo * TailPeak.core C.fiveLayout t) := by
  conv => lhs; rw [C.ok.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  change _ = -(C.lo * ((C.c-t)*(C.d-t)*(C.j-t)))
  unfold lo c d j
  ring

theorem lop : 0 < C.lo := by
  have hs : (C.D.P false).eval C.one.t < 0 := C.one.sign false
  have he := C.low C.τ
  rw [τ,sub_add_cancel] at he
  rw [he,neg_lt_zero] at hs
  let h := C.fiveLayout
  exact pos_of_mul_pos_left hs (mul_pos (mul_pos (sub_pos.mpr h.τc)
    (sub_pos.mpr (h.τv.trans h.vd))) (sub_pos.mpr (h.τv.trans (h.vd.trans h.dj)))).le

theorem width (e : Bool) : Middle.Width (taylor C.zero (C.D.W e)) :=
  Origin.moved_width C.pos
    ⟨natDegree_sub_le_of_le (C.ok.deg _ _) (C.ok.deg _ _),C.ok.widths _,C.ok.pos _⟩

theorem sheet (u v : Bool) : Sheet (C.S u v) 8 :=
  ⟨(natDegree_taylor _ _).trans_le (C.ok.sheet u v).degree,by
    intro t ht
    rw [S,taylor_eval]
    exact (C.ok.sheet u v).nonneg _ (add_nonneg ht C.pos.le)⟩

theorem top (u v : Bool) : (C.S u v).coeff 8 = C.scale v :=
  (Origin.moved_top (C.ok.sheet u v).degree _).trans (C.ok.lead_eq _ _)

theorem read (u v : Bool) (t : ℝ) : (C.S u v).eval t =
    C.hi*C.fiveLayout.X t*(C.F v).eval t - C.lo*TailPeak.core C.fiveLayout t*(C.J u).eval t := by
  rw [← C.high,S,P,F,J,taylor_eval,taylor_eval,taylor_eval,taylor_eval,
    Data.Q,eval_add,eval_mul,eval_mul,C.low]
  ring

theorem evalE (t : ℝ) : C.E.eval t = (C.F true).eval t - (C.F false).eval t := by
  simp only [E,F,Data.W,taylor_eval,eval_sub]

theorem evalW (t : ℝ) : C.W.eval t = (C.J true).eval t - (C.J false).eval t := by
  simp only [W,J,Data.W,taylor_eval,eval_sub]

theorem odd_zero : (C.J true).eval 0 = 0 := by
  rw [J,taylor_eval,zero_add]
  exact C.ok.root _ _ 0

theorem ray (v : Bool) : SPR.N8.Early.Ray (C.S true v) := by
  refine ⟨?_, (C.sheet true v).nonneg⟩
  rw [C.read,C.odd_zero,mul_zero,sub_zero,← C.high]
  have hf : 0 < (C.F v).eval 0 := by
    rw [F,taylor_eval,zero_add]
    exact C.ok.first _ _ (C.ok.bands false true true v 0 0 (by decide))
  rw [C.high,Five.Layout.X,sub_zero,sub_zero,sub_zero,sub_zero]
  have hr := C.rp
  exact mul_pos (mul_pos C.hp (mul_pos (mul_pos (mul_pos hr
    (hr.trans (C.rc.trans (C.cw.trans C.ws)))) (hr.trans (C.rc.trans
    (C.cw.trans (C.ws.trans (C.sd.trans C.dh)))))) (hr.trans (C.rc.trans
    (C.cw.trans (C.wm.trans (C.mp.trans C.pl))))))) hf
end Chart
end
end SPR.N9.Pole44
