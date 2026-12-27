import SPR.N9.Fall.Width
import SPR.N9.Fall.Squeeze
import SPR.N9.Normal.Chords

/-!
# The low product bound from the first pair alone
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


private theorem log_pair (b : Pin F.D 1 true) :
    step F.a b.t F.s + step F.a b.t F.π < step F.a b.t F.c := by
  have he := F.ear.balance b F.valid true false (by decide) (by decide)
  rw [F.ear.edge_growth b F.valid false true (by decide),
    F.ear.edge_growth b F.valid true false (by decide),
    F.ear.weak_growth b F.valid false,F.ear.weak_growth b F.valid true] at he
  have hm : F.η < b.t := b.after true false 0 (by decide) (by decide)
  have hc : b.t < F.c := b.right 2 (by decide) (by decide)
  have hb := F.aη.trans hm
  have hv := hc.trans F.cv
  have hd := hv.trans F.vd
  have hh := hv.trans F.vh
  have hj := hh.trans F.hj
  have hg := F.valid.bands true false false true 1 2 (by decide)
  change F.B < F.γ at hg
  have h₀ := step_middle F.aρ F.ρη hm
  have h₁ := step_left hb F.rp F.ra
  have h₂ := step_right hb hd (F.dk.trans F.kh)
  have h₃ := step_right hb (hd.trans (F.df.trans F.fB)) hg
  have h₄ := step_right hb hj F.jδ
  have h₅ := step_right hb (hh.trans F.hL) (F.LN.trans F.Nl)
  have h₆ := step_neg hb (hj.trans (F.jl.trans F.lz))
  have h₇ := step_neg hb (hh.trans (F.hn.trans (F.nW.trans F.Wo)))
  linarith! only [he,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

private theorem convert_product {a b c s i : ℝ} (hab : a < b) (hc : b < c)
    (hs : b < s) (hi : b < i) (h : step a b s + step a b i < step a b c) :
    (s-c)*(i-c) < (c-a)*(c-b) := by
  have hu : (s-b)*(i-b)*(c-a) < (s-a)*(i-a)*(c-b) := by
    have ha := sub_pos.mpr (hab.trans hc)
    have hb := sub_pos.mpr hc
    have h₁ := sub_pos.mpr (hab.trans hs)
    have h₂ := sub_pos.mpr hs
    have h₃ := sub_pos.mpr (hab.trans hi)
    have h₄ := sub_pos.mpr hi
    rw [← Real.log_lt_log_iff (mul_pos (mul_pos h₂ h₄) ha) (mul_pos (mul_pos h₁ h₃) hb),
      Real.log_mul (mul_pos h₂ h₄).ne' ha.ne', Real.log_mul (mul_pos h₁ h₃).ne' hb.ne',
      Real.log_mul h₂.ne' h₄.ne',Real.log_mul h₁.ne' h₃.ne']
    unfold step changeLog at h
    rw [← neg_sub s a,← neg_sub s b,← neg_sub i a,← neg_sub i b,
      ← neg_sub c a,← neg_sub c b] at h
    simp only [Real.log_neg_eq_log] at h
    linarith only [h]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hab).le
  linarith only [hu]

theorem product (b : Pin F.D 1 true) : F.Product := by
  have hm : F.η < b.t := b.after true false 0 (by decide) (by decide)
  have hc : b.t < F.c := b.right 2 (by decide) (by decide)
  have hb := F.aη.trans hm
  have hh := convert_product hb hc (hc.trans F.cs) (hc.trans F.cπ) (F.log_pair b)
  unfold Product
  rw [sq]
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right F.ξπ _) (sub_pos.mpr F.cs)).trans
    (hh.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left hb _) (sub_pos.mpr F.ac)))

end Frame

end
end SPR.N9.Fall

