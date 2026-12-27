import SPR.N9.TwoPrices.Gap
import SPR.N9.Revisit.Physical

/-!
# A root-only separation on the identical direct or inverted source
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate

def source (C : Layout) : Source :=
  ⟨C.D,C.ok,C.threeL,C.three,C.four,C.fourH,C.five,C.six,C.seven,C.sevenH⟩

theorem source_gap (C : Layout) :
    1 < 2*(C.v-C.b)*(3/C.v+1/(C.p-C.v)+2/(C.q-C.v)) :=
  physical (source C)

theorem coarse (C : Layout) :
    1 < 2*(C.v-C.π)*(3/C.v+1/(C.y-C.v)+2/(C.δ-C.v)) := by
  have hp := C.yj.trans C.jp
  have hv := C.vy.trans hp
  have hd := hv.trans (C.pN.trans C.Nδ)
  have h₁ := one_div_le_one_div_of_le (sub_pos.mpr C.vy) (sub_le_sub_right hp.le C.v)
  have h₂ : 2/(C.q-C.v) ≤ 2/(C.δ-C.v) := by
    exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hd)
      (sub_le_sub_right C.δq.le C.v)
  have h₃ := C.bs.trans (C.su.trans C.uv)
  have h₄ := C.zero_v
  have h₅ := sub_pos.mpr hv
  have h₆ := sub_pos.mpr (hd.trans C.δq)
  exact (source_gap C).trans_le (mul_le_mul (mul_le_mul_of_nonneg_left
    (sub_le_sub_left C.πb.le _) two_pos.le) (add_le_add (add_le_add le_rfl h₁) h₂)
    (by positivity) (mul_pos two_pos (sub_pos.mpr (C.πb.trans h₃))).le)

end
end SPR.N9.TwoPrices
