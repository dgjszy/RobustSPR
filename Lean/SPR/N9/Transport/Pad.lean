import SPR.N9.Transport.Signs
import SPR.N9.Origin.Translate

/-!
# Compactify the backward comparison on the original physical axis
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- In compact coordinates this is t ↦ t+c, with infinity fixed. -/
def push (c x : ℝ) := 1 - (1-x)/(1+c*(1-x))

variable {c x y : ℝ}

theorem push_one (c : ℝ) : push c 1 = 1 := by simp [push]

theorem push_pos (hc : 0 < c) (hx : 0 ≤ x) (ht : x ≤ 1) : 0 < push c x := by
  have ha := sub_nonneg.mpr ht
  unfold push
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  rcases lt_or_eq_of_le ht with hl|rfl
  · linarith only [hx,mul_pos hc (sub_pos.mpr hl)]
  simp

theorem push_lt (hc : 0 ≤ c) (h : x < y) (hy : y ≤ 1) :
    push c x < push c y := by
  have hp := sub_nonneg.mpr hy
  have hq := sub_pos.mpr (h.trans_le hy)
  unfold push
  rw [sub_lt_sub_iff_left,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem push_coord (hc : 0 ≤ c) (hx : 0 ≤ x) :
    push c (x/(1+x)) = (x+c)/(1+(x+c)) := by
  have hm : 1-x/(1+x) = 1/(1+x) := by field_simp; ring
  rw [push,hm]
  field_simp
  ring

def pad (c : ℝ) (P : ℝ[X]) := compactScalarPolynomial 9 (taylor (-c) P)

theorem pad_zero (c : ℝ) (P : ℝ[X]) : (pad c P).eval 0 = P.eval (-c) := by
  rw [pad,eval_compactScalarPolynomial,compactScalarEval_zero,coeff_zero_eq_eval_zero,
    taylor_eval,zero_add]

theorem pad_phys (hc : 0 ≤ c) (hx : 0 ≤ x) {P : ℝ[X]} (hd : P.natDegree ≤ 9) :
    (pad c P).eval (push c (x/(1+x))) = P.eval x / (1 + (x+c)) ^ 9 := by
  rw [push_coord hc hx,pad,eval_compactScalarPolynomial,compactScalarEval_at_physical
    ((natDegree_taylor _ _).trans_le hd) (add_nonneg hx hc),taylor_eval,add_neg_cancel_right]

theorem pad_inf (c : ℝ) {P : ℝ[X]} (hd : P.natDegree ≤ 9) :
    (pad c P).eval (push c 1) = P.coeff 9 := by
  rw [push_one,pad,eval_compactScalarPolynomial,compactScalarEval_one,Origin.moved_top hd]

theorem prior (R : Realization K b d) (hc : 0 < c) {P : ℝ[X]} (hd : P.natDegree ≤ 9)
    (hp : 0 < P.eval (-c))
    (hs : ∀ i : Fin 10, d.chart.live i → 0 ≤ (R.support.row i).height * P.eval (R.t i))
    (hz : b.coeff 0 = 0 → P.eval 0 = 0)
    (ht : b.coeff 9 = 0 → 0 ≤ P.coeff 9) : d.chart = .positive := by
  by_contra hn
  let y (i : Fin 10) := push c (R.support.row i).coord
  have hy : StrictMono y := fun _ j hij ↦
    push_lt hc.le (R.support.ordered hij) (R.support.row j).axis.2
  have ha : 0 < y 0 := push_pos hc (R.support.row 0).axis.1 (R.support.row 0).axis.2
  have he : (-(pad c P)).natDegree ≤ 9 := by
    rw [natDegree_neg]
    exact compactScalarPolynomial_degree_le _ _
  have h0 : (-(pad c P)).eval 0 < 0 := by rw [eval_neg,pad_zero]; exact neg_neg_of_pos hp
  apply h0.not_ge
  apply before_first hy ha he
  intro i
  rw [eval_neg]
  rcases eq_or_lt_of_le (R.support.row i).axis.1 with h|h
  · have hh := hz ((R.support.row i).origin h.symm).1
    have hp := pad_phys hc.le (show (0 : ℝ) ≤ 0 from le_rfl) hd
    simp only [hh,zero_div] at hp
    simp [y,← h,hp]
  rcases lt_or_eq_of_le (R.support.row i).axis.2 with h'|h'
  · have hi : d.chart.live i := (R.mode.live_iff i).mpr ⟨h,h'⟩
    have hx := ((R.support.row i).physical_data ⟨h,h'⟩).2.1
    change R.t i / (1+R.t i) = _ at hx
    have hs' := sign_height R hi (hs i hi)
    rw [if_neg hn] at hs'
    unfold y
    rw [← hx,pad_phys hc.le (R.pos hi).le hd,mul_neg,← mul_div_assoc,← neg_div,
      ← neg_mul,← neg_one_mul ((-1:ℝ)^i.val)]
    exact div_nonneg hs' (pow_nonneg (by linarith only [R.pos hi,hc]) _)
  have hi : i = 9 := by
    by_contra hm
    have hh := R.support.ordered (lt_of_le_of_ne (Fin.le_last i) hm)
    exact (h'.not_lt (hh.trans_le (R.support.row 9).axis.2))
  subst i
  have hh := ht ((R.support.row 9).infinity h').1
  unfold y
  rw [h',pad_inf _ hd]
  norm_num
  exact hh

end
end SPR.N9.Transport

