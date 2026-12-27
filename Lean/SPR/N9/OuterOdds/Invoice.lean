import SPR.N9.OuterOdds.Root
import SPR.N9.OuterOdds.Opening
import SPR.N9.OuterOdds.Transfer
import SPR.N9.OuterOdds.Endpoint

/-!
# Third contact with its first-pole correction

A saving in the first derivative exactly compensates for the change
of origin in the reading at b. The remaining late factor is retained.
-/
noncomputable section
namespace SPR.N9.OuterOdds
open Twelve SPR.N8

variable (C : Pole44.Chart)

def increase := 1 + (C.b-C.τ) / (C.x-C.b) * gap C C.h
def mass := (C.r-C.τ)*(C.s-C.τ)/((C.c-C.τ)*(C.η-C.τ))

theorem increase_eq (hs : C.row = 6) (L : Twin.Pair) :
    increase C = benefit (C.capture hs L) := by
  unfold increase
  change 1 + _ = 1 + (C.b-C.τ)*((C.h-C.x)/((C.h-C.τ)*(C.x-C.b)))
  unfold gap
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem increase_pos : 0 < increase C := by
  have h₁ := C.τr.trans (C.ra.trans C.ab)
  have h₂ := C.bc.trans (C.cd.trans C.dx)
  exact add_pos one_pos (mul_pos (div_pos (sub_pos.mpr h₁)
    (sub_pos.mpr h₂)) (gap_pos C C.xh))

theorem mass_pos : 0 < mass C :=
  div_pos (mul_pos (sub_pos.mpr C.τr) (sub_pos.mpr C.τs))
    (mul_pos (sub_pos.mpr C.τc)
      (sub_pos.mpr (C.τr.trans (C.ra.trans (C.aρ.trans C.ρη)))))

theorem bill (hs : C.row = 6) :
    increase C * ((C.b-C.r)/(C.b-C.τ)) *
      ((C.s-C.b)*(C.w-C.b)/(C.c-C.b)) < mass C * (C.i-C.τ) := by
  obtain ⟨L,_,h⟩ := C.single_origins hs
  have he := early_spend _ h
  rw [← increase_eq C hs L] at he
  change increase C * ((C.b-C.r)*(C.s-C.b)*(C.π-C.b)/(C.b*(C.c-C.b))) <
    mass C*((C.τ-C.α)/C.τ)*(C.i-C.τ) at he
  have hr := sub_pos.mpr (C.ra.trans C.ab)
  have hb := sub_pos.mpr (C.τr.trans (C.ra.trans C.ab))
  have hp := C.τp.trans (C.τr.trans (C.ra.trans C.ab))
  have hc := sub_pos.mpr C.bc
  have hg := sub_pos.mpr (C.bc.trans (C.cw.trans C.ws))
  have hi := sub_pos.mpr (C.τw.trans (C.wπ.trans C.πi))
  have hw := mul_lt_mul_of_pos_left (sub_lt_sub_right C.wπ C.b)
    (mul_pos (mul_pos (increase_pos C) hr) hg)
  apply (mul_lt_mul_iff_left₀ hb).mp
  rw [← mul_div_assoc, div_lt_iff₀ (mul_pos hp hc)] at he
  have hm := mul_lt_mul_of_pos_left (discount C hs) (mul_pos (mass_pos C) hi)
  field_simp
  linarith only [hw,he,mul_lt_mul_of_pos_right hm hc]

theorem weak_root (hs : C.row = 6) :
    (C.a-C.τ)*(C.b-C.τ)*(C.ν-C.τ) <
      2*((C.s-C.a)*(C.s-C.b)*(C.ν-C.s)) := by
  have hm := C.τw.trans C.wm
  have hn := (C.mγ hs).trans C.γν
  have h₁ := C.bc.trans (C.cw.trans C.ws)
  have hh := mul_pos (sub_pos.mpr (C.ab.trans h₁)) (sub_pos.mpr h₁)
  have he := (C.two_prices hs).2
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hm)).mp
  linarith only [mul_lt_mul_of_pos_right he (sub_pos.mpr (hm.trans hn)),
    mul_pos hh (mul_pos (sub_pos.mpr hn) (sub_pos.mpr C.τs))]

end SPR.N9.OuterOdds
end
