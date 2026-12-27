import SPR.N9.Ratio.Cubic
import SPR.N9.Ratio.Peel

/-!
# Transport of a strict chord across three known double roots

The same polynomial is used on both pairs, with no condition on any
extra zeros left in its nonnegative cubic quotient.
-/

namespace SPR.N9.Ratio

open Polynomial SPR.General.RadiusBound

variable {p : ℝ[X]} {a b c d u v w : ℝ}

theorem growth_iff (k : ℕ) (ha : 0 < a) (hab : a < b)
    (hpa : 0 < p.eval a) (hpb : 0 < p.eval b) :
    k * step a b 0 < growth a b p ↔ b ^ k * p.eval a < a ^ k * p.eval b := by
  have hb := ha.trans hab
  rw [← Real.log_lt_log_iff (mul_pos (pow_pos hb _) hpa) (mul_pos (pow_pos ha _) hpb),
    Real.log_mul (pow_pos hb _).ne' hpa.ne',Real.log_mul (pow_pos ha _).ne' hpb.ne',
    Real.log_pow,Real.log_pow,step,sub_zero,sub_zero,growth,changeLog,changeLog]
  constructor <;> intro h <;> linarith

theorem Sheet.chord_growth (h : Sheet p 3) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d)
    (pa : 0 < p.eval a) (pb : 0 < p.eval b) (pc : 0 < p.eval c) (pd : 0 < p.eval d)
    (he : k * step a b 0 < growth a b p) : k * step c d 0 < growth c d p := by
  rw [growth_iff k ha hab pa pb] at he
  rw [growth_iff k hc hcd pc pd]
  rcases hk with rfl | rfl
  · simp only [pow_one] at he ⊢
    exact h.transfer ha hab hc hcd hac hbd he
  · exact h.transfer_sq ha hab hc hcd hac hbd he

/-- The two pairs can be separated by one or more prescribed zeros. -/
theorem three_chord (hs : Sheet p 9) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (zu : p.eval u = 0) (zv : p.eval v = 0) (zw : p.eval w = 0)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d)
    (pa : 0 < p.eval a) (pb : 0 < p.eval b) (pc : 0 < p.eval c) (pd : 0 < p.eval d)
    (he : k * step a b 0 + 2 * (step a b u + step a b v + step a b w) < growth a b p) :
    k * step c d 0 + 2 * (step c d u + step c d v + step c d w) < growth c d p := by
  obtain ⟨q,hq⟩ := hs.peel hu huv hvw zu zv zw
  rw [hq.rate pa pb,add_comm] at he
  rw [hq.rate pc pd,add_comm]
  exact add_lt_add_right (hq.sheet.chord_growth hk ha hab hc hcd hac hbd
    (hq.pos pa) (hq.pos pb) (hq.pos pc) (hq.pos pd) (lt_of_add_lt_add_left he)) _

end SPR.N9.Ratio
