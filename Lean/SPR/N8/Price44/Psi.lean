import SPR.N8.Price44.Mixed
import SPR.N8.Price44.Endpoints

/-!
# The positive part of the true derivative estimate
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

omit C in
theorem upperPsi {p q r : Fr} (hp : Hi p A.P) (hq : Lo q A.i)
    (hr : (1 : Fr).le (3 * q) = true → Lo r A.t)
    (hs : (1 : Fr).le (3 * q) = false → Hi r A.t) :
    Hi (2 * p + r / q - (1 + 3 * r)) A.psi := by
  by_cases hd : 0 < q.d ∧ 0 < q.n ∧ 0 < r.d
  · obtain ⟨hd,hn,hz⟩ := hd
    have he := exactVal r hz
    have hv : 0 < val q := by unfold val; positivity
    have ha : A.t/A.i ≤ A.t/val q :=
      div_le_div_of_nonneg_left A.tp.le hv (below hq hd)
    apply (((h2.mul hp).add (he.2.div (exactVal q hd).1 hv)).clip
      (l1.add (l3.mul he.1))).weaken (le_max_left _ _)
    apply max_le_max le_rfl
    have hi : A.t/val q-3*A.t ≤ val r/val q-3*val r := by
      apply le_of_mul_le_mul_right _ hv
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ hv.ne',div_mul_cancel₀ _ hv.ne']
      by_cases hb : (1:Fr).le (3*q) = true
      · have hh : 1 ≤ 3*val q := by
          apply le_of_mul_le_mul_right _ (show (0:ℝ) < q.d by positivity)
          rw [mul_assoc,show val q * q.d = q.n from div_mul_cancel₀ _ (by positivity)]
          change decide (1*(1*q.d) ≤ 3*q.n*1) = true at hb
          simp only [one_mul,mul_one,decide_eq_true_eq] at hb
          rw [one_mul]
          exact_mod_cast hb
        linarith only [mul_nonneg (sub_nonneg.mpr (below (hr hb) hz)) (sub_nonneg.mpr hh)]
      · have hh : 3*val q ≤ 1 := by
          apply le_of_mul_le_mul_right _ (show (0:ℝ) < q.d by positivity)
          rw [mul_assoc,show val q * q.d = q.n from div_mul_cancel₀ _ (by positivity)]
          change ¬ decide (1*(1*q.d) ≤ 3*q.n*1) = true at hb
          simp at hb
          rw [one_mul]
          exact_mod_cast hb.le
        have hh' := above (hs (Bool.eq_false_iff.mpr hb)) hz
        linarith only [mul_nonneg (sub_nonneg.mpr hh') (sub_nonneg.mpr hh)]
    linarith only [hi,ha]
  · apply vacuous (le_max_left _ _)
    change (1*p.d*(r.d*q.n))*(1*(1*r.d)) = 0
    by_cases he : q.n = 0
    · simp [he]
    by_cases hu : r.d = 0
    · simp [hu]
    have hf : 0 < q.d := by
      by_contra! hn
      have := hq.le
      simp [Nat.eq_zero_of_le_zero hn,he] at this
    exact (hd ⟨hf,Nat.pos_of_ne_zero he,Nat.pos_of_ne_zero hu⟩).elim

theorem psiH {p : Fr} (hp : Hi p A.P) : Hi (psi c p) A.psi := by
  apply upperPsi hp (il C)
  · intro h; simpa only [if_pos h] using tl C
  · intro h; simpa only [h,Bool.false_eq_true,↓reduceIte] using th C

end Test

end
end SPR.N8.Price44
