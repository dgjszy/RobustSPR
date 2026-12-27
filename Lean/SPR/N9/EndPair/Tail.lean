import SPR.N9.EndPair.Assign
import SPR.N9.TwinSlide.Choice

/-!
# An affine remainder gives both a declining factor and a uniform price
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth Terminal RightPair TwinFee

theorem rem_pos (i : Bool) : 0 < val C.remainder i := by
  rw [C.val_rem,neg_pos]
  have h := C.neg_q
  have ha := C.remA
  rw [C.affine_eval] at h ha
  rcases le_total (C.rem.coeff 1) 0 with e|e
  · exact lt_of_le_of_lt
      (add_le_add_right (mul_le_mul_of_nonpos_left
        (C.P.αp.le.trans (C.span.lower i)) e) _) ha
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (C.span.upper i) e) _) h

theorem favorable (hr : C.rem.coeff 1 ≤ 0) : Down C.remainder⁻¹ := by
  constructor
  · exact fun i => inv_pos.mpr (C.rem_pos i)
  · apply inv_anti₀ (C.rem_pos false)
    change val C.remainder false ≤ val C.remainder true
    rw [C.val_rem,C.val_rem,neg_le_neg_iff]
    exact add_le_add_right (mul_le_mul_of_nonpos_left C.pq.le hr) _
  intro i
  rw [dot_inv,C.dot_rem,neg_nonpos]
  exact mul_nonneg (mul_nonneg (inv_pos.mpr (C.rem_pos i)).le (neg_nonneg.mpr hr))
    (inv_pos.mpr (C.rem_pos i)).le

theorem unfavorable (hr : 0 < C.rem.coeff 1) :
    C.remainder = const (C.rem.coeff 1) * (-C.S C.far) := by
  have he : C.far*C.rem.coeff 1 = -C.rem.coeff 0 := div_mul_cancel₀ _ hr.ne'
  apply SecPair.ext
  · intro i
    rw [C.val_rem,val_mul,val_const,val_neg,Span.val_shift]
    linarith only [he]
  intro i
  rw [C.dot_rem,dot_mul,dot_const,val_const,dot_neg,Span.dot_shift]
  ring

def ratioPole := -C.S C.farPole * (-C.S C.W)⁻¹

theorem ratio_down : Down C.ratioPole := TwinSlide.far_down C.span C.move.pw C.move.wo

theorem ratio_eq : C.ratioPole * (-C.S C.W) = -C.S C.farPole := by
  rw [ratioPole,mul_assoc,mul_comm _ (-C.S C.W),
    cancel (fun i => ((C.span.finalFactor C.qW).pos i).ne'),mul_one]

theorem tail :
    ∃ (a : ℝ) (F : Jet), 0 < a ∧ Down F ∧
      Price F (1 + C.span.gap/(2*(C.W-C.q))) (1/(2*(C.W-C.q))) ∧
      F*(C.remainder*(-C.S C.W)) = const a*(-C.S C.l)*(-C.S C.farPole) := by
  rcases le_or_gt (C.rem.coeff 1) 0 with hr|hr
  · have e := C.favorable hr
    have he := e.mul C.ratio_down
    have h := Price.full C.span C.ql C.lW.le
    have hg := C.span.pos
    have hw : 0 < C.W-C.span.q := sub_pos.mpr C.qW
    refine ⟨1,_,zero_lt_one,(C.span.finalFactor C.ql).mul he,
      Price.extra h (by positivity) he,?_⟩
    rw [const_one,one_mul]
    calc
      _ = (-C.S C.l)*(C.remainder*C.remainder⁻¹)*(C.ratioPole*(-C.S C.W)) := by ring
      _ = _ := by rw [cancel (fun i => (C.rem_pos i).ne'),mul_one,C.ratio_eq]
  have hf := C.lz.trans (C.beyond hr)
  obtain ⟨hd,hp⟩ := TwinSlide.either_price C.span C.ql C.move.pw C.move.wo C.lW.le hf
    (C.remote hr)
  refine ⟨_,_,hr,hd,hp,?_⟩
  rw [C.unfavorable hr]
  calc
    _ = const (C.rem.coeff 1)*(-C.S C.l)*
        ((-C.S C.far)*(-C.S C.far)⁻¹)*(C.ratioPole*(-C.S C.W)) := by unfold ratioPole; ring
    _ = _ := by
      rw [cancel (fun i => ((C.span.finalFactor (C.ql.trans hf)).pos i).ne'),mul_one,C.ratio_eq]

end Chart

end
end SPR.N9.EndPair
