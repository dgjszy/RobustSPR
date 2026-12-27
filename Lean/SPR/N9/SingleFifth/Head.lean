import SPR.N9.SingleFifth.Ends

/-!
# Keep the two ratios of the fifth point, rather than estimating
the entire head at the fourth point
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)

def cross := (t.v - t.r) / (t.v - t.c) * ((t.v - t.s) / (t.v - 1))
def stretch := (t.v - t.i) / (t.v - t.u)
def lean := (t.h - t.v) / t.h * ((t.β - t.v) / t.β)

theorem sv : t.s < t.v := t.su.trans t.uv
theorem cv : t.c < t.v := t.cs.trans t.sv
theorem iv : t.i < t.v := t.iu.trans t.uv
theorem cross_pos : 0 < t.cross :=
  mul_pos (div_pos (sub_pos.mpr (t.rw.trans t.vp)) (sub_pos.mpr t.cv))
    (div_pos (sub_pos.mpr t.sv) (sub_pos.mpr t.vp))
theorem stretch_gt : 1 < t.stretch :=
  (one_lt_div (sub_pos.mpr t.uv)).mpr (sub_lt_sub_left t.iu _)
theorem lean_pos : 0 < t.lean :=
  mul_pos (div_pos (sub_pos.mpr (t.xv.trans t.xh)) t.hp)
    (div_pos (sub_pos.mpr (t.xv.trans t.xb)) t.βp)

end SPR.N9.SingleScale.Layout
namespace SPR.N9.SingleFifth
open Twelve SPR.N8 SingleScale
variable (C : Pole44.Chart) (hs : C.row = 6) (L : Twin.Pair)

def shift := -C.ε / C.v
theorem vp : 0 < C.v := C.τp.trans (C.τw.trans (C.wu.trans C.uv))
theorem shift_pos : 0 < shift C := div_pos (neg_pos.mpr C.ordered) (vp C)

theorem head_eq :
    (C.realFifth hs L).head * (1 + shift C) =
      (C.v - C.r) / (C.v - C.c) * ((C.v - C.s) / (C.v - C.ξ)) * ((C.v - C.α) / C.v) := by
  let F := C.realFifth hs L
  have hv := vp C
  have hc : 0 < C.v - C.c := sub_pos.mpr F.cv
  have hx : 0 < C.v - C.ξ := sub_pos.mpr F.ξv
  have he := sub_pos.mpr (C.ordered.trans hv)
  change (C.v - C.r) * (C.v - C.s) * (C.v - C.α) / ((C.v - C.c) * (C.v - C.ε) * (C.v - C.ξ))*
    (1 + -C.ε / C.v) = _
  field_simp
  ring

theorem cross_eq :
    (readout C).cross = (C.v - C.r) / (C.v - C.c) * ((C.v - C.s) / (C.v - C.w)) := by
  change (rel C C.v - rel C C.r) / (rel C C.v - rel C C.c)*
    ((rel C C.v - rel C C.s) / (rel C C.v - 1)) = _
  rw [← fourth C]
  simp only [diff,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']

theorem head :
    (readout C).cross * ((C.τ - C.α) / C.τ) < (C.realFifth hs L).head * (1 + shift C) := by
  rw [head_eq,cross_eq]
  have hc := C.cw.trans (C.ws.trans C.sv)
  have hr := C.ra.trans (C.ab.trans (C.bc.trans hc))
  have hx := C.ξs.trans C.sv
  have hq := div_lt_div_of_pos_left (sub_pos.mpr C.sv) (sub_pos.mpr hx)
    (sub_lt_sub_left C.wξ C.v)
  have ha : (C.τ - C.α) / C.τ < (C.v - C.α) / C.v := by
    rw [div_lt_div_iff₀ C.τp (vp C)]
    linarith only [mul_pos C.αp (sub_pos.mpr (C.τw.trans (C.ws.trans C.sv)))]
  have hd := div_pos (sub_pos.mpr hr) (sub_pos.mpr hc)
  exact mul_lt_mul (mul_lt_mul_of_pos_left hq hd) ha.le
    (div_pos (sub_pos.mpr C.ατ) C.τp)
    (mul_pos hd (div_pos (sub_pos.mpr C.sv) (sub_pos.mpr hx))).le

end SPR.N9.SingleFifth
end
