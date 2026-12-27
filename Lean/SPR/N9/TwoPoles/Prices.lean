import SPR.N9.Single.Bound

/-!
# One quadratic at all four remote roots
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

theorem τc : C.τ < C.c := C.τr.trans C.rc
theorem τj : C.τ < C.j := C.τc.trans (C.cw.trans (C.ws.trans C.sj))
theorem ηc : C.η < C.c := C.ηb.trans C.bc
theorem cd : C.c < C.d := C.cw.trans (C.ws.trans C.sd)
theorem τx : C.τ < C.x := C.τc.trans (C.cd.trans C.dx)
theorem xh : C.x < C.h := C.xy.trans C.yh
theorem τh : C.τ < C.h := C.τx.trans C.xh
theorem ph : 0 < C.h := C.τp.trans C.τh
theorem pj : 0 < C.j := C.ph.trans C.hj
theorem jl : C.j < C.l := C.jp.trans C.pl
theorem hl : C.h < C.l := C.hj.trans C.jl
theorem νl : C.ν < C.l := C.νN.trans C.Nl

/-- A common normalization for odd and even readings at the two late pairs. -/
def quote (L : Twin.Pair) (t : ℝ) := L.val t / t^2

theorem price_rise {L : Twin.Pair} (h : C.Fact L)
    {a b : ℝ} (ha : C.h ≤ a) (hb : C.j ≤ b) (hab : a < b)
    (extra : C.h < a ∨ C.j < b) : quote L a < quote L b := by
  have hh := C.ph
  have hj := C.pj
  have h₁ := hh.trans_le ha
  have h₂ := hj.trans_le hb
  have h₃ := Single.small C h
  have h₄ : L.p * (1/a + 1/b) < 2*L.m := by
    have he : 1/a + 1/b < 1/C.h + 1/C.j := by
      rcases extra with h'|h'
      · exact add_lt_add_of_lt_of_le (one_div_lt_one_div_of_lt hh h')
          (one_div_le_one_div_of_le hj hb)
      · exact add_lt_add_of_le_of_lt (one_div_le_one_div_of_le hh ha)
          (one_div_lt_one_div_of_lt hj h')
    refine (mul_lt_mul_of_pos_left he L.pp).trans_le ?_
    field_simp
    linarith only [h₃]
  rw [quote,quote,div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold Twin.Pair.val Twin.quad
  field_simp at h₄
  linear_combination (b-a)*h₄

theorem last_quote {L : Twin.Pair} (h : C.Fact L) :
    quote L C.h < quote L C.l :=
  C.price_rise h le_rfl C.jl.le C.hl (.inr C.jl)

end
end SPR.N9.Pole44.Chart
