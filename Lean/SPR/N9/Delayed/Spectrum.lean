import SPR.N9.Delayed.Windows
import SPR.N9.Reprice.End
import SPR.N9.Terminal.Rate

/-!
# Factorization and the two given double zeros
-/
namespace SPR.N9.Delayed
noncomputable section

open Polynomial Bands Ratio Shift
open SPR.N9.Terminal

namespace Chart
variable (C : Chart)

open SPR.General.RadiusBound

def rootAt (j : Fin 16) := Classical.choose (C.root j)
theorem lower (j : Fin 16) : C.lowEnd j < C.rootAt j :=
  (Classical.choose_spec (C.root j)).1.1
theorem upper (j : Fin 16) : C.rootAt j < C.highEnd j :=
  (Classical.choose_spec (C.root j)).1.2
theorem vanishes (j : Fin 16) : C.L.eval (C.rootAt j) = 0 :=
  (Classical.choose_spec (C.root j)).2

theorem ordered : StrictMono C.rootAt := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact ((C.upper _).trans_le (C.separate i)).trans (C.lower _)

def earlyRoots (i : Fin 14) := C.rootAt i.castSucc.castSucc
def first := C.rootAt 14
def last := C.rootAt 15
def leadL := C.L.coeff 16
def prior := nodeProduct C.earlyRoots

theorem pFirst : C.p < C.first := C.lower 14
theorem firstN : C.first < C.N := C.upper 14
theorem δLast : C.δ < C.last := C.lower 15
theorem lastQ : C.last < C.q := C.upper 15

theorem early (i : Fin 14) : C.earlyRoots i < C.p := by
  exact (C.ordered.monotone (show i.castSucc.castSucc ≤ (13 : Fin 16) from by
    change i.val ≤ 13; omega)).trans_lt
    (C.upper 13)

theorem allRoots : C.L = Polynomial.C C.leadL *
    ((C.prior * (X-Polynomial.C C.first)) * (X-Polynomial.C C.last)) := by
  have h := Shift.factor C.ordered.injective C.bound C.vanishes
  unfold nodeProduct at h
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at h
  exact h

theorem lead_ne : C.leadL ≠ 0 := by
  intro he
  have hv := C.sign0.ne
  rw [C.allRoots,he,map_zero,zero_mul,eval_zero] at hv
  exact hv rfl

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open Set Topology

theorem pq : C.p < C.q := C.pN.trans (C.Nδ.trans C.δq)
theorem zp : 0 < C.p := (C.origin.trans (C.ωα.trans C.αz)).trans
  (sub_lt_sub_right (C.one.right 2 (by decide) (by decide) |>.trans
    (C.seven.left 2 (by decide) (by decide))) _)
def B : Span := ⟨C.p,C.q,C.pq⟩

theorem pin (b : Bool) : (C.sheet false true).eval (C.B.node b) = 0 := by
  rw [sheet,taylor_eval]
  cases b
  · change (C.D.Q false true).eval (C.seven.t-C.zero+C.zero) = _
    rw [sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  · change (C.D.Q false true).eval (C.sevenH.t-C.zero+C.zero) = _
    rw [sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)

theorem flat : jet C.B (C.sheet false true) = 0 := by
  apply read_zero C.pin
  intro b
  have hp := C.zp.trans_le (C.B.lower b)
  have hm : IsLocalMin (fun t => (C.sheet false true).eval t) (C.B.node b) := by
    filter_upwards [Ioi_mem_nhds hp] with t ht
    rw [C.pin b,sheet,taylor_eval]
    exact (C.ok.sheet false true).nonneg _ (add_nonneg (le_of_lt ht) C.pos.le)
  exact hm.hasDerivAt_eq_zero ((C.sheet false true).hasDerivAt _)

theorem corner (u v : Bool) :
    C.sheet u v = C.Vw * C.H u + C.Xw * C.F v := by
  apply Polynomial.funext
  intro t
  simp only [sheet,Vw,Xw,H,F,taylor_eval,Data.Q,eval_add,eval_mul]

theorem cross :
    C.L = C.H true*C.F false*C.sheet false true + C.H false*C.F true*C.sheet true false := by
  apply Polynomial.funext
  intro t
  rw [L,taylor_eval,diagonal C.D false true]
  simp only [H,F,sheet,eval_add,eval_mul,taylor_eval,Bool.not_true,Bool.not_false]

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

abbrev S (t : ℝ) := C.B.shift t

def evenCore := C.S C.ρ*C.S C.π*C.S C.γ
def oddCore := C.B.X*C.S C.ξ*C.S C.K

theorem jetX :
    jet C.B C.Xw = const C.hi*(C.S C.r*C.S C.s*C.S C.h*C.S C.l) := by
  have he : C.Xw = Polynomial.C C.hi*((X-Polynomial.C C.r)*(X-Polynomial.C C.s)*
      (X-Polynomial.C C.h)*(X-Polynomial.C C.l)) := by
    apply Polynomial.funext
    intro t
    simp only [C.high,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

theorem jetV :
    jet C.B C.Vw = const C.lo*(C.S C.c*C.S C.d*C.S C.j) := by
  have he : C.Vw = Polynomial.C C.lo*((X-Polynomial.C C.c)*(X-Polynomial.C C.d)*
      (X-Polynomial.C C.j)) := by
    apply Polynomial.funext
    intro t
    simp only [C.low,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

theorem jetF :
    jet C.B (C.F true) = const (C.lead true true) * (C.evenCore*C.S C.δ) := by
  have he : C.F true = Polynomial.C (C.lead true true)*
      ((X-Polynomial.C C.ρ)*(X-Polynomial.C C.π)*(X-Polynomial.C C.γ)*(X-Polynomial.C C.δ)) := by
    apply Polynomial.funext
    intro t
    simp only [C.Fplus,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

theorem jetH :
    jet C.B (C.H false) = const (C.lead false false) * (C.oddCore*C.S C.N) := by
  have he : C.H false = Polynomial.C (C.lead false false)*
      (X*(X-Polynomial.C C.ξ)*(X-Polynomial.C C.K)*(X-Polynomial.C C.N)) := by
    apply Polynomial.funext
    intro t
    simp only [C.Hplus,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open SPR.N8

def width (e : Bool) := taylor C.zero (C.D.W e)
def focus (e : Bool) := C.lead e e
def normWidth (e : Bool) := Polynomial.C (C.focus e)⁻¹ * C.width e

theorem coeffs (e : Bool) : Middle.Width (C.width e) :=
  Origin.moved_width C.pos
    ⟨natDegree_sub_le_of_le (C.ok.deg _ _) (C.ok.deg _ _),C.ok.widths _,C.ok.pos _⟩

theorem focus_pos (e : Bool) : 0 < C.focus e := C.lead_pos _ _

theorem normal (e : Bool) : Middle.Width (C.normWidth e) := by
  have hw := C.coeffs e
  have hp := inv_pos.mpr (C.focus_pos e)
  constructor
  · exact (natDegree_C_mul_le _ _).trans hw.degree
  · intro i
    rw [normWidth,coeff_C_mul]
    exact mul_nonneg hp.le (hw.coeff i)
  · intro t ht
    rw [normWidth,eval_mul,eval_C]
    exact mul_pos hp (hw.pos t ht)

theorem regular (e : Bool) :
    C.width e = Polynomial.C (C.focus e) * C.normWidth e := by
  rw [normWidth,← mul_assoc,← map_mul,mul_inv_cancel₀ (C.focus_pos e).ne',map_one,one_mul]

theorem even : C.width true = C.F true - C.F false := by
  rw [width,Data.W,map_sub]
  rfl
theorem odd : C.width false = C.H true - C.H false := by
  rw [width,Data.W,map_sub]
  rfl

theorem oddEval (t : ℝ) :
    (C.normWidth false).eval t = cubic 0 C.ξ C.K t*(C.N-t) +
      (C.lead false true / C.focus false)*cubic C.ω C.η C.k t*(t-C.n) := by
  rw [normWidth,eval_mul,eval_C,C.odd,eval_sub,C.Hminus,C.Hplus]
  have hp := C.focus_pos false
  rw [show C.lead false false = C.focus false from rfl]
  unfold cubic
  field_simp
  ring

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

abbrev E := jet C.B (C.width true)
abbrev D₀ := jet C.B (C.width false)
abbrev topF := jet C.B (C.F true)
abbrev topH := jet C.B (C.H false)
abbrev evenW := jet C.B C.Xw
abbrev oddW := jet C.B C.Vw
abbrev full := jet C.B C.L

theorem selected : C.oddW*C.topH + C.evenW*C.topF = 0 := by
  have he := C.flat
  rw [C.corner,map_add,map_mul,map_mul] at he
  exact he

theorem phase : C.full = C.topF*C.topH*((-C.evenW)*C.E + C.oddW*C.D₀) := by
  have hs : jet C.B (C.sheet true false) = (-C.evenW)*C.E + C.oddW*C.D₀ := by
    rw [C.corner,E,D₀,C.even,C.odd,map_add,map_mul,map_mul,map_sub,map_sub]
    have he := C.selected
    unfold evenW oddW topF topH at he
    unfold evenW oddW
    linear_combination he
  rw [full,C.cross,map_add,map_mul,C.flat,mul_zero,zero_add,map_mul,map_mul,hs]
  rw [mul_comm (jet C.B (C.H false))]
 
theorem tension :
    C.full = (-C.evenW)*C.topF*(C.topF*C.D₀+C.topH*C.E) := by
  rw [C.phase]
  linear_combination C.topF*C.D₀*C.selected

theorem by_roots :
    C.full = const C.leadL*((jet C.B C.prior * C.S C.first)*C.S C.last) := by
  rw [full,C.allRoots]
  simp only [map_mul,map_sub,jet_C,jet_X]
  rfl

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open SPR.General.RadiusBound
def Z (x : ℝ) := (C.q-x)⁻¹
def total := C.Z (C.earlyRoots 0)+
  (C.Z (C.earlyRoots 1)+
  (C.Z (C.earlyRoots 2)+
  (C.Z (C.earlyRoots 3)+
  (C.Z (C.earlyRoots 4)+
  (C.Z (C.earlyRoots 5)+
  (C.Z (C.earlyRoots 6)+
  (C.Z (C.earlyRoots 7)+
  (C.Z (C.earlyRoots 8)+
  (C.Z (C.earlyRoots 9)+
  (C.Z (C.earlyRoots 10)+
  (C.Z (C.earlyRoots 11)+
  (C.Z (C.earlyRoots 12)+
  (C.Z (C.earlyRoots 13))))))))))))))

theorem prior_eq : jet C.B C.prior =
    C.S (C.earlyRoots 0)*
    (C.S (C.earlyRoots 1)*
    (C.S (C.earlyRoots 2)*
    (C.S (C.earlyRoots 3)*
    (C.S (C.earlyRoots 4)*
    (C.S (C.earlyRoots 5)*
    (C.S (C.earlyRoots 6)*
    (C.S (C.earlyRoots 7)*
    (C.S (C.earlyRoots 8)*
    (C.S (C.earlyRoots 9)*
    (C.S (C.earlyRoots 10)*
    (C.S (C.earlyRoots 11)*
    (C.S (C.earlyRoots 12)*
    (C.S (C.earlyRoots 13)))))))))))))) := by
  unfold prior nodeProduct
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,map_mul,map_sub,jet_X,jet_C]
  rfl

theorem shift_rate (x : ℝ) (h : x < C.q) : Exact (C.S x) (C.Z x) := by
  unfold Exact S Z
  rw [Span.dot_shift,Span.val_shift,Span.high]
  exact (mul_inv_cancel₀ (sub_pos.mpr h).ne').symm

theorem one_rate (x : ℝ) (h : x < C.q) : Cost (C.S x) (C.Z x) :=
  ⟨sub_pos.mpr h,(C.shift_rate x h).le⟩

theorem early_rate (i : Fin 14) : Exact (C.S (C.earlyRoots i)) (C.Z (C.earlyRoots i)) :=
  C.shift_rate _ ((C.early i).trans C.pq)

theorem exact_prior : Exact (jet C.B C.prior) C.total := by
  rw [C.prior_eq]
  exact (C.early_rate 0).mul (
    (C.early_rate 1).mul (
    (C.early_rate 2).mul (
    (C.early_rate 3).mul (
    (C.early_rate 4).mul (
    (C.early_rate 5).mul (
    (C.early_rate 6).mul (
    (C.early_rate 7).mul (
    (C.early_rate 8).mul (
    (C.early_rate 9).mul (
    (C.early_rate 10).mul (
    (C.early_rate 11).mul (
    (C.early_rate 12).mul (
    (C.early_rate 13))))))))))))))

end Chart

end
end SPR.N9.Delayed
