import SPR.N9.DoubleFour.Frame
import SPR.N9.DoubleFour.Conflict

/-!
# Turning both derivatives into reciprocal products
-/

namespace SPR.N9.DoubleFour

noncomputable section


variable {u v t : ℝ}

private theorem forward (h₁ : 0 < u + t) (h₂ : 0 < v + t) :
    1/(v+t)-1/(u+t) = -(v-u)/((u+t)*(v+t)) := by
  field_simp
  ring

private theorem backward (h₁ : 0 < t - u) (h₂ : 0 < t - v) :
    1/(t-v)-1/(t-u) = (v-u)/((t-u)*(t-v)) := by
  field_simp
  ring

private theorem forward' (b : ℝ) (h₁ : 0 < u + t) (h₂ : 0 < v + t) :
    (v+b)*(1/(v+t))-(u+b)*(1/(u+t)) = (v-u)*((t-b)/((u+t)*(v+t))) := by
  field_simp
  ring

private theorem backward' (b : ℝ) (h₁ : 0 < t - u) (h₂ : 0 < t - v) :
    (v+b)*(1/(t-v))-(u+b)*(1/(t-u)) = (v-u)*((t+b)/((t-u)*(t-v))) := by
  field_simp
  ring

namespace Frame
variable (F : Frame)

theorem initial :
    0 < 2*F.U/(F.U+F.T)+2*F.U/(F.U+F.B)-1+F.U/(F.D-F.U)-2*F.U/(1-F.U) := by
  have h := mul_pos F.up F.early
  have ht := div_lt_div_of_pos_left (mul_pos (by norm_num : (0:ℝ)<2) F.up)
    (add_pos F.up F.tp) (add_lt_add_right F.ta F.U)
  have hu := mul_one_div_cancel F.up.ne'
  simp only [body,div_eq_mul_inv] at h ht hu ⊢
  linarith only [h,ht,hu]

theorem ordinary :
    1/(F.U*F.V)-2/((F.U+F.T)*(F.V+F.T))-2/((F.U+F.B)*(F.V+F.B)) <
      4/((1-F.U)*(1-F.V))-1/((F.D-F.U)*(F.D-F.V))+9/(4*F.C^2) := by
  have hu := sub_pos.mpr F.uv
  have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
    (mul_pos (add_pos F.up F.tp) (add_pos F.vp F.tp))
    (mul_le_mul (add_le_add_right F.ta.le F.U) (add_le_add_right F.ta.le F.V)
      (add_pos F.vp F.tp).le (add_pos F.up F.ap).le)
  have ha := forward (add_pos F.up F.ap) (add_pos F.vp F.ap)
  have hb := forward (add_pos F.up F.bp) (add_pos F.vp F.bp)
  have hc := forward (t := 0) (by simpa using F.up : 0 < F.U+0) (by simpa using F.vp : 0 < F.V+0)
  have hd := backward (sub_pos.mpr F.ud) (sub_pos.mpr F.vd)
  have hw := backward (sub_pos.mpr F.uw) (sub_pos.mpr F.vw)
  have hh := F.diff
  apply (mul_lt_mul_iff_right₀ hu).mp
  simp only [body,add_zero,div_eq_mul_inv] at ha hb hc hd hw ht hh ⊢
  linarith only [hh,ha,hb,hc,hd,hw,mul_le_mul_of_nonneg_left ht hu.le]

theorem weighted :
    F.κ/F.T < 5/F.C+4*(1+F.B)/((1-F.U)*(1-F.V))-(F.D+F.B)/((F.D-F.U)*(F.D-F.V)) := by
  have hu := sub_pos.mpr F.uv
  have ht : F.κ/F.T = F.B/(F.U*F.V) := by
    rw [div_eq_div_iff F.tp.ne' (mul_pos F.up F.vp).ne',← F.prod,mul_comm]
  have ha := forward' F.B (add_pos F.up F.ap) (add_pos F.vp F.ap)
  have hb := forward' F.B (add_pos F.up F.bp) (add_pos F.vp F.bp)
  have hc := forward' F.B (t := 0)
    (by simpa using F.up : 0 < F.U+0) (by simpa using F.vp : 0 < F.V+0)
  have hd := backward' F.B (sub_pos.mpr F.ud) (sub_pos.mpr F.vd)
  have hw := backward' F.B (sub_pos.mpr F.uw) (sub_pos.mpr F.vw)
  have hh := F.paid
  have hm := mul_pos hu (div_pos (sub_pos.mpr F.ba)
    (mul_pos (add_pos F.up F.ap) (add_pos F.vp F.ap)))
  rw [ht]
  apply (mul_lt_mul_iff_right₀ hu).mp
  simp only [body,add_zero,div_eq_mul_inv] at ha hb hc hd hw hh hm ⊢
  linarith only [hh,ha,hb,hc,hd,hw,hm]

include F in
theorem impossible : False :=
  Window.impossible ⟨F.B,F.T,F.C,F.U,F.V,F.D,F.κ,F.s,F.bp,F.bt,F.ta.trans F.ac,
    F.up,F.uv,F.vd,F.dw,F.sp,F.ss,F.price,F.prod,F.charge,F.compare,
    F.initial,F.ordinary,F.weighted⟩

end Frame

end
end SPR.N9.DoubleFour

