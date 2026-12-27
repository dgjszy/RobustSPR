import SPR.N9.Horizon.Signs
import SPR.N8.Head.Propagation
import SPR.N9.Quintic.Terms

/-!
# Transfer a strict comparison through two terminal poles
-/

namespace SPR.N9.Horizon

noncomputable section

open Polynomial SPR.N8.Head

variable {r a b c l j z A B : ℝ} {p : ℝ[X]}

def compareLine (p : ℝ[X]) (r l j A B : ℝ) :=
  p - (C A * X + C B) * (X - C r) * (X - C l) * (X - C j)

theorem compare_eval (x : ℝ) :
    (compareLine p r l j A B).eval x = p.eval x - (A * x + B)*((x-r)*(l-x)*(j-x)) := by
  simp only [compareLine,eval_sub,eval_mul,eval_add,eval_C,eval_X]
  ring

private theorem compare_degree (hd : p.natDegree ≤ 5) (ht : 0 ≤ p.coeff 5) :
    (compareLine p r l j A B).natDegree ≤ 5 ∧
      0 ≤ (compareLine p r l j A B).coeff 5 := by
  have hm : (C A * X + C B).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  have hn := (show Quintic.Terms (C A * X + C B) 0
    ((C A * X + C B).coeff 1) ((C A * X + C B).coeff 0) from ⟨hm,rfl,rfl⟩)
  have hk := (((hn.times r).times l).times j).degree
  have hl : _ ≤ 5 := hk.trans (Nat.le_succ _)
  refine ⟨(natDegree_sub_le _ _).trans (max_le hd hl),?_⟩
  unfold compareLine
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hk.trans_lt (Nat.lt_succ_self _)),sub_zero]
  exact ht

/-- A line through the quotient at b which strictly dominates at c and weakly at z
must lie below the quotient at a. Neither pole needs to be simple. -/
theorem push (hd : p.natDegree ≤ 5) (ht : 0 ≤ p.coeff 5)
    (pr : 0 ≤ p.eval r) (pl : 0 ≤ p.eval l)
    (ha : r < a) (hb : a < b) (hc : b < c) (hl : c < l) (hj : c < j)
    (hz : l < z) (hjz : j < z)
    (pb : value p r l j b = A * b + B) (pc : value p r l j c < A * c + B)
    (pz : value p r l j z ≤ A * z + B) : A * a + B < value p r l j a := by
  by_contra! pa
  have hrb := ha.trans hb
  have hrc := hrb.trans hc
  have hbl := hc.trans hl
  have hbj := hc.trans hj
  rw [value,div_le_iff₀ (mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr (hb.trans hbl)))
    (sub_pos.mpr (hb.trans hbj)))] at pa
  rw [value,div_eq_iff (mul_pos (mul_pos (sub_pos.mpr hrb) (sub_pos.mpr hbl))
    (sub_pos.mpr hbj)).ne'] at pb
  rw [value,div_lt_iff₀ (mul_pos (mul_pos (sub_pos.mpr hrc) (sub_pos.mpr hl))
    (sub_pos.mpr hj))] at pc
  rw [value,div_le_iff₀ (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (sub_pos.mpr (hrc.trans (hl.trans hz))) (sub_neg.mpr hz)) (sub_neg.mpr hjz))] at pz
  obtain ⟨he,hf⟩ := compare_degree (l := l) (r := r) (j := j) (A := A) (B := B) hd ht
  apply six _ he hf ha hb hc hl hz
  · simpa [compare_eval] using pr
  · rw [compare_eval]; exact sub_nonpos.mpr pa
  · rw [compare_eval]; exact sub_eq_zero.mpr pb
  · rw [compare_eval]; exact sub_neg.mpr pc
  · simpa [compare_eval] using pl
  rw [compare_eval]
  exact sub_nonpos.mpr pz

end
end SPR.N9.Horizon

