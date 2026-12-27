import SPR.N9.Descent.Five
import SPR.N9.Descent.Late

/-!
# The reverse comparison gives both the price floor and an upper bound for s
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace FrameBound

variable (F : Frame) {Q f : ℝ}

theorem cr : F.r < F.c := F.rb.trans F.bc
theorem cs : F.c < F.s := F.cu.trans F.us
theorem ci : F.c < 1 := F.cu.trans F.ui
theorem si : F.s < 1 := F.sv.trans F.last
theorem ri : F.r < 1 := F.rb.trans F.bi
theorem rp : 0 < F.r := F.ap.trans F.ar

theorem linear (hf : 1 < f) (h : g F f < g F F.v) {t : ℝ} (ht : F.v < t) :
    (F.s - F.ξ) * (t - F.r) < (F.c - F.r) * (t - F.ξ) := by
  have hc := sub_pos.mpr (cr F)
  have hx := sub_pos.mpr (vx F)
  have hv := sub_pos.mpr (vr F)
  have hd := reverse_dist F hf h
  have hh : (F.s - F.ξ) * (F.v - F.r) < (F.c - F.r) * (F.v - F.ξ) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ((ci F).trans hf)).le
    exact hd.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left (cs F) f) (mul_pos hc hx))
  have hs : F.s - F.ξ < F.c - F.r := by
    apply lt_of_mul_lt_mul_right _ hv.le
    exact hh.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left (xar F) F.v) hc)
  linarith only [hh,mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)]

theorem floor (hf : 1 < f) (h : g F f < g F F.v) : 1 - F.α < fee F f := by
  have he := linear F hf h (F.last.trans hf)
  have hg : 1 < g F f := by
    have ht := F.last.trans hf
    rw [g,lt_div_iff₀ (mul_pos (sub_pos.mpr ((vc F).trans ht))
      (sub_pos.mpr ((vx F).trans ht)))]
    linarith only [he]
  have hh : 1 - F.α ≤ 1 - F.α / f :=
    sub_le_sub_left (div_le_self F.S.L.nonneg hf.le) _
  exact lt_mul_of_one_lt_right (sub_pos.mpr F.S.L.small) hg |>.trans_le
    (mul_le_mul_of_nonneg_right hh (zero_lt_one.trans hg).le)

theorem shape (hf : 1 < f) (h : g F f < g F F.v) :
    (F.s - F.π) * (1 - F.r) < (F.c - F.r) * (1 - F.π) := by
  linarith only [linear F hf h F.last,mul_pos (sub_pos.mpr F.xp) (sub_pos.mpr (ci F))]

def span : Range :=
  ⟨F.S.p,F.π,F.S.L.sp,F.S.L.lt,F.good.p1,F.good.small⟩

abbrev R := F.r / F.b
abbrev P := F.S.p * F.π
abbrev U := (F.c - F.r) / (1 - F.r)

theorem Ru : R F < 1 := (div_lt_one F.bp).mpr F.rb
theorem Up : 0 < U F := div_pos (sub_pos.mpr (cr F)) (sub_pos.mpr (ri F))

theorem pa : P F * F.b < F.α := by
  rw [← F.rel,mul_comm F.ρ,← mul_assoc]
  exact mul_lt_mul_of_pos_left F.br (mul_pos F.S.gain F.S.L.sp)

theorem PR : P F < R F := (lt_div_iff₀ F.bp).mpr ((pa F).trans (F.aa.trans F.ar))

end FrameBound
end
end SPR.N9.Descent

