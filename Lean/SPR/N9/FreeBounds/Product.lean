import SPR.N9.FreeBounds.First
import SPR.N9.FreeBounds.Mono
import SPR.N9.FreeCalc.Gaps

/-!
# Cancel the shared contribution when increasing E, Q and a
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range}

theorem pair_step {e E q Q a A : ℝ} (he : e ≤ E) (hq : q ≤ Q) (ha : a ≤ A)
    (hp : 0 ≤ e) (ht : 0 ≤ q) (hv : 0 ≤ a) :
    (e + a) * (q + a) / (1 + q + e + a) ≤ (E + A) * (Q + A) / (1 + Q + E + A) := by
  have he' := hp.trans he
  have ha' := hv.trans ha
  have h₁ := upfrac (add_le_add he ha) (add_nonneg hp hv)
    (add_pos_of_pos_of_nonneg one_pos ht)
  have h₂ := upfrac (add_le_add hq le_rfl : q + A ≤ Q + A) (add_nonneg ht ha')
    (add_pos_of_pos_of_nonneg one_pos he')
  have h₃ := mul_le_mul h₁ (add_le_add_right ha q)
    (add_nonneg ht hv) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (add_nonneg he' ha')
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_assoc,← add_assoc] at h₃
  rw [← mul_div_assoc,← mul_div_assoc,
    show 1 + E + (q + A) = 1 + q + E + A by ring,show 1 + E + (Q + A) = 1 + Q + E + A by ring] at h₄
  exact h₃.trans h₄

theorem upper_G (h : Fits v t) (r : First f t) : t.G ≤ val (gaps v f).G := by
  have hh := pair_step r.E h.Q r.A.le t.Ep.le t.Qp.le t.ap.le
  rw [← t.q_eq] at hh
  refine hh.trans (ratio_upper (prod_upper (addU le_rfl le_rfl)
    (addU le_rfl le_rfl) (add_nonneg (nn _) (nn _))) ?_ ?_)
  · rw [sum,sum,sum,unit]
  · rw [sum,sum,sum,unit]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg one_pos (nn _)) (nn _)) (nn _)


end SPR.N9.FreeBounds
end
