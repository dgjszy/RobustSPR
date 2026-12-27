import SPR.N9.SingleChord.Reserve
import SPR.N9.SingleChord.Fourth

/-!
# A second bound on the same fee from the fourth value

Unlike the derivative bound it retains the position of the root u.
-/
noncomputable section
namespace SPR.N9.SingleChord
open SingleScale SPR.N8
variable (C : Pole44.Chart)

theorem discounted :
    let t := readout C
    C.rows.U / (C.ξ - C.w) * (1 - t.κ) * (1 - t.N) =
      (1 + (-C.ε) / C.w) * (t.u - 1) * (C.oddScale * (rel C C.N - 1)) / (t.β * t.ν) := by
  rw [cancel_odd]
  have ht := sub_pos.mpr C.τw
  have hw := C.τp.trans C.τw
  have hb := sub_pos.mpr (C.τw.trans C.wβ)
  have hn := sub_pos.mpr (C.τw.trans C.wν)
  have hy := sub_pos.mpr C.wβ
  have hz := sub_pos.mpr C.wν
  change _ * (1 - 1 / rel C C.β) * (1 - 1 / rel C C.ν) =
    (1 + (-C.ε) / C.w) * (rel C C.u - 1) * (C.oddScale * (rel C C.N - 1)) / (rel C C.β * rel C C.ν)
  simp only [rel]
  field_simp
  ring

theorem ceiling (hs : C.row = 6) (L : Twin.Pair) :
    let t := readout C
    C.rows.U / (C.ξ - C.w) * (1 - t.κ) * (1 - t.N) * (t.u + t.rebate) < (1 + t.offset) * (t.u - 1) := by
  let t := readout C
  have hu := sub_pos.mpr t.up
  have hk := div_pos (neg_pos.mpr C.ordered) (C.τp.trans C.τw)
  have hh := (div_lt_div_of_pos_left (neg_pos.mpr C.ordered)
    (sub_pos.mpr C.τw) (sub_lt_self C.w C.τp)).trans (shifted C hs L).2
  have ho := opening C hs L
  have hb : (t.u + t.rebate) * (C.oddScale * (rel C C.N - 1)) < t.β * t.ν :=
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (sub_lt_self _ one_pos)
      C.oddScale_pos) (add_pos (one_pos.trans t.up) t.rebate_pos)).trans ho
  dsimp only
  rw [discounted,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos t.βp t.np)]
  have hv := mul_lt_mul_of_pos_left hb (mul_pos (add_pos one_pos hk) hu)
  have he := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (add_lt_add_right hh 1) hu) (mul_pos t.βp t.np)
  dsimp only [t] at hv he
  linarith only [hv,he]

theorem fourth_limit (hs : C.row = 6) (L : Twin.Pair) :
    let t := readout C
    t.fee * (1 - t.κ) * (1 - t.N) * (t.u + t.rebate) < (1 + t.o) * (1 + t.offset) * (t.u - 1) := by
  let t := readout C
  have hk := t.kX.trans t.X1
  have hh := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (fourth_value C) (sub_pos.mpr hk))
    (sub_pos.mpr (t.nk.trans hk))) (add_pos (one_pos.trans t.up) t.rebate_pos)
  have hv := mul_lt_mul_of_pos_left (ceiling C hs L) (add_pos one_pos t.op)
  dsimp only [t] at hh hv
  dsimp only
  linarith only [hh,hv]

end SPR.N9.SingleChord
end
