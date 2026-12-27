import SPR.N9.Pole44.Placement
import SPR.N9.Pole44.Separation
import SPR.N9.Pole44.Window

/-!
# Combining the early rows with the nonnegative width derivative
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

theorem odd_jet {x : ℝ} (hx : 0 < x) :
    ∃ e : ℝ, HasDerivAt C.odd e x ∧ 0 ≤ C.odd x + x*e := by
  have hh := ((C.W.hasDerivAt x).const_mul (C.cost true)).div (hasDerivAt_id' x) hx.ne'
  refine ⟨_,hh,?_⟩
  have hw := C.width false
  have hd : 0 ≤ C.W.derivative.eval x := by
    have he := (le_div_iff₀ (hw.pos _ hx)).mp (hw.slope_nonneg hx)
    simpa only [zero_mul] using! he
  have he : C.odd x + x*((C.cost true*C.W.derivative.eval x*x -
      C.cost true*C.W.eval x*1)/x^2) = C.cost true*C.W.derivative.eval x := by
    unfold odd
    field_simp
    ring
  exact he.ge.trans' (mul_nonneg (C.cp true).le hd)

def rows : Rows := by
  let P := C.place
  have hp := P.wp
  refine ⟨P,C.odd,Classical.choose (C.odd_jet hp),
    (Classical.choose_spec (C.odd_jet hp)).1,(Classical.choose_spec (C.odd_jet hp)).2,
    ?_,?_,?_,?_⟩
  · exact sub_eq_zero.mp ((mul_eq_zero.mp ((C.upperSheet C.a).symm.trans C.at_a)).resolve_left
      (C.sp _).ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp ((C.upperSheet C.b).symm.trans C.at_b)).resolve_left
      (C.sp _).ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp ((C.upperFull hp).symm.trans C.at_w)).resolve_left
      (C.sp _).ne')
  intro t ht
  exact nonneg_of_mul_nonneg_right
    ((C.upperFull ht).symm.trans_ge ((C.sheet false true).nonneg t ht.le)) (C.sp true)

def board : Coord := ⟨C.rows,C.separation,C.price,C.yh⟩

variable {L : SPR.N8.Twin.Pair} (H : C.Fact L)

include H in
theorem Lpos : 0 < L.val C.s := by
  have hs : 0 < (C.S true false).eval C.s := by
    rw [C.read,← C.high]
    have hx : C.P.eval C.s = 0 := C.P_four.second
    rw [hx,zero_mul,zero_sub,neg_pos,C.lower_J]
    have ht : TailPeak.core C.fiveLayout C.s < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.mpr (C.cw.trans C.ws)) (sub_pos.mpr C.sd)) (sub_pos.mpr C.sj)
    have hb := C.sd.trans (C.dx.trans C.xβ)
    have hn := C.sd.trans (C.dh.trans C.hν)
    have he := C.ηb.trans (C.bc.trans (C.cw.trans C.ws))
    have hg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr he) (sub_pos.mpr hb)) (sub_pos.mpr hn)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg C.lop ht)
      (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos (C.lp _ _))
        C.fiveLayout.spos) hg)
  rw [H,Five.Layout.S,Five.Layout.R] at hs
  exact pos_of_mul_pos_right (pos_of_mul_pos_right
    (pos_of_mul_pos_right hs (C.sp _).le) (sq_nonneg _)) (sq_nonneg _)

def stage (L : SPR.N8.Twin.Pair) (H : C.Fact L) : Frame :=
  ⟨C.board,L,C.scale false/C.scale true,div_pos (C.sp _) (C.sp _),C.Lpos H⟩
end Chart
end
end SPR.N9.Pole44
