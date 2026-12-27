import SPR.N9.Pole44.Last

/-!
# The two last contacts pay for the pole without changing the root product
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

open SPR.N8.Chord

theorem product (hh₇ : C.row = 7) (F : TailPeak.Frame) (hf : F.toLayout = C.fiveLayout) :
    C.m * C.p < C.h * C.l := by
  suffices hh : C.p/C.m < Chord.dist C.m C.p C.h * Chord.dist C.m C.p C.l by
    have he := F.lastGap F.mp
    rw [hf] at he
    exact he hh
  let f := Chord.dist C.m C.p
  have hm := C.dh.trans (C.hj.trans (C.jm hh₇))
  have hc := C.cw.trans C.wm
  have hx := C.ξs.trans C.su
  have hx' := hx.trans C.um
  have hh := C.ra.trans (C.aρ.trans (C.ρη.trans C.ηξ))
  have h₀ := extra C.ordered C.rp
    (C.shift_bound.trans (sub_lt_sub_left (C.ra.trans (C.aρ.trans C.ρη)) _)) hx' C.mp
  have h₁ := left C.mp C.su.le C.um
  have h₂ := left C.mp C.ρc.le hc
  have h₃ := left C.mp C.πd.le hm
  have h₄ := left C.mp C.γj.le (C.jm hh₇)
  have h₅ : Chord.dist C.m C.p C.δ < Chord.dist C.m C.p C.N := by
    have he := F.terminal (i := C.N) (j := C.δ)
    rw [hf] at he
    exact (he C.mN C.Nδ C.δp).2
  have h₆ : f C.s * f C.ρ * f C.π * f C.γ * f C.δ ≤
      f C.u * f C.c * f C.d * f C.j * f C.N := by
    unfold f
    gcongr <;> first | assumption | exact h₅.le | unfold Chord.dist; positivity
  have he : 0 < f C.u * f C.c * f C.d * f C.j * f C.N := by
    have hp : 0 < f C.N := by
      unfold f
      exact (Chord.dist_nonneg _ _ _).trans_lt h₅
    exact mul_pos (mul_pos (mul_pos (mul_pos (Middle.dist_pos C.um C.mp)
      (Middle.dist_pos hc C.mp)) (Middle.dist_pos hm C.mp)) (Middle.dist_pos (C.jm hh₇) C.mp)) hp
  have hr : 0 < f C.r := Middle.dist_pos (hh.trans hx') C.mp
  have ht := mul_lt_mul_of_pos_right h₀ he
  apply lt_of_mul_lt_mul_right _ hr.le
  apply lt_of_mul_lt_mul_right _ he.le
  have hv := mul_le_mul_of_nonneg_left h₆
    (mul_nonneg (mul_nonneg (Chord.dist_nonneg C.m C.p C.h) (Chord.dist_nonneg C.m C.p C.l)) hr.le)
  have hz := C.ratio hh₇
  dsimp only [f] at *
  linarith only [ht,hv,hz]
end Chart
end
end SPR.N9.Pole44
