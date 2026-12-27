import SPR.N9.Fifth115.Joint

/-!
# Restore the fifth row of the actual Single pair
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8 SPR.N9.Twelve
variable (C : Chart)

def oddScale := C.lead false false / C.lead false true

theorem oddScale_pos : 0 < C.oddScale := div_pos (C.lp _ _) (C.lp _ _)

theorem scaled_fifth :
    C.scale false * (C.gain false*C.oddScale) = C.lo*C.lead false false := by
  rw [← mul_assoc,gain,← mul_assoc,C.cancelC,mul_assoc,oddScale,
    mul_div_cancel₀ _ (C.lp false true).ne']

def realFifth (hs : C.row = 6) (L : Twin.Pair) : (C.capture hs L).Fifth where
  v := C.v
  ε := C.ε
  ξ := C.ξ
  u := C.u
  N := C.N
  θ := C.oddScale
  θp := C.oddScale_pos
  e0 := C.ordered
  ex := C.ηξ
  xp := C.ξπ
  iu := C.iu
  uv := C.uv
  sv := C.sv
  vd := C.vd
  vn := C.νN
  nN := C.Nδ.trans C.δn
  actual := by
    have he := C.at_v
    rw [C.read,C.xread hs L,C.evalF0,C.evalJ0,sub_eq_add_neg] at he
    apply mul_left_cancel₀ (C.sp false).ne'
    rw [mul_zero,mul_add,← mul_assoc (C.scale false) (_*_)]
    change _ + C.scale false*(C.gain false*C.oddScale)*_ = 0
    rw [C.scaled_fifth]
    refine Eq.trans ?_ he
    congr 1
    · change C.hi*C.lead true false*((C.capture hs L).weak C.v *
        ((C.v-C.α)*(C.v-C.i)*(C.v-C.k)*(C.v-C.n))) = _
      simp only [mul_left_comm,mul_assoc]
    change C.lo*C.lead false false *
      ((C.v-C.c)*(C.v-C.d)*(C.v-C.j)*((C.v-C.ε)*(C.v-C.ξ)*(C.v-C.u)*(C.v-C.N))) =
        -(C.lo*((C.c-C.v)*(C.d-C.v)*(C.j-C.v)) * _)
    rw [← neg_sub C.c,← neg_sub C.d,← neg_sub C.j]
    simp only [mul_neg,neg_neg,mul_comm,mul_left_comm,mul_assoc]

end
end SPR.N9.Pole44.Chart
