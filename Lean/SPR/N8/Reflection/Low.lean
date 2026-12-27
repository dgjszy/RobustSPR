import SPR.N8.Third.Physical
import SPR.N8.Head.Widths

/-!
# The two low spectra at the direct zero endpoint

Keep the upper even end fixed and vary the odd end. Both spectra
are monic of degree seven after removing the physical zero and a
positive scale. At the first actual even root both are strictly
positive, even if their values at the old origin were zero.
-/

namespace SPR.N8.Witness.OneEnd

open Polynomial SPR.General SPR.General.RadiusBound View Third

noncomputable section

variable {K : Box 8} {W : Witness K} (R : W.OneEnd false)

/-- The common cubic of weak even roots, with positive constant. -/
def polar : ℝ[X] := (C (R.root 1)-X)*(C (R.root 3)-X)*(C (R.root 5)-X)

theorem eval_polar (t : ℝ) :
    R.polar.eval t = (R.root 1-t)*(R.root 3-t)*(R.root 5-t) := by
  simp only [polar,eval_mul,eval_sub,eval_C,eval_X]

/-- The two spectra before the last even-end change. -/
def lowSheet (o : Bool) :=
  C (evenAxis W.poly).leadingCoeff⁻¹ * (oddAxis W.poly * H K false o) -
    R.polar * E K false true

theorem low_physical (o : Bool) (t : ℝ) :
    (View.spectrum K W.poly false true o).eval t =
      (evenAxis W.poly).leadingCoeff * t * (R.lowSheet o).eval t := by
  have hp : 0 < (evenAxis W.poly).leadingCoeff := R.leading
  have he := R.four.factor (leadingCoeff_ne_zero.mp R.leading.ne') t
  rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,he]
  simp only [lowSheet,eval_mul,eval_sub,eval_C,eval_polar,ev,od,Bool.false_eq_true,↓reduceIte]
  field_simp
  ring

theorem low_zero (o : Bool) {t : ℝ} (ht : 0 < t)
    (he : (View.spectrum K W.poly false true o).eval t = 0) : (R.lowSheet o).eval t = 0 := by
  rw [R.low_physical] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_pos R.leading ht).ne'

theorem low_nonneg (o : Bool) {t : ℝ} (ht : 0 < t) : 0 ≤ (R.lowSheet o).eval t := by
  have hh := W.spectrum_nonneg false true o t ht
  rw [R.low_physical] at hh
  exact nonneg_of_mul_nonneg_right hh (mul_pos R.leading ht)

theorem low_monic (o : Bool) : (R.lowSheet o).Monic ∧ (R.lowSheet o).natDegree = 7 := by
  let B := (X-C (R.root 1))*(X-C (R.root 3))*(X-C (R.root 5))
  have hb : B.Monic := ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hd : B.natDegree = 3 := by
    simp only [B,natDegree_mul ((monic_X_sub_C (R.root 1)).mul (monic_X_sub_C (R.root 3))).ne_zero
      (monic_X_sub_C (R.root 5)).ne_zero,natDegree_mul (monic_X_sub_C (R.root 1)).ne_zero
      (monic_X_sub_C (R.root 3)).ne_zero,natDegree_X_sub_C]
  let Y := C (evenAxis W.poly).leadingCoeff⁻¹ * (oddAxis W.poly * H K false o)
  have hq : Y.natDegree ≤ 6 := (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans
    (Nat.add_le_add (oddAxis_degree_le (natDegree_numeratorPoly_le _)) (H_degree _ _ _)))
  have he : R.lowSheet o = Y + B * evenEnd K true := by
    change Y - R.polar * evenEnd K true = _
    unfold polar B
    ring
  have hd' := (end_degree K true).1
  have ht : (R.lowSheet o).coeff 7 = 1 := by
    have hh : B.coeff 3 = 1 := hd ▸ hb.coeff_natDegree
    rw [he,coeff_add,coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide : 6 < 7)),
      zero_add,show 7 = 3+4 by rfl,coeff_mul_add_eq_of_natDegree_le hd.le hd',hh,evenEnd_top,
      one_mul]
  have hle : (R.lowSheet o).natDegree ≤ 7 := by
    rw [he]
    exact natDegree_add_le_of_degree_le (hq.trans (by decide))
      (natDegree_mul_le.trans (Nat.add_le_add hd.le hd'))
  have hh := hle.antisymm (le_natDegree_of_ne_zero (ht.trans_ne one_ne_zero))
  exact ⟨show (R.lowSheet o).leadingCoeff = 1 by rw [leadingCoeff,hh,ht],hh⟩

theorem odd_zero (j : Fin 6) (hj : j.val % 2 = 0) :
    (oddAxis W.poly).eval (R.root j) = 0 := by
  have hh : W.phase.rootLevel (R.event (idx false j)) % 2 = 0 := by
    rw [R.level]
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  exact W.phase.odd_axis_root _ hh

/-- The first physical upper even root is strictly before all three
weak odd roots in the selected configuration. -/
theorem low_first (o : Bool) (i : Fin W.chart.rows) (h : W.band false 0 true < R.root 0) :
    0 < (R.lowSheet o).eval (W.band false 0 true) := by
  let x := W.band false 0 true
  have hn : oddAxis W.poly ≠ 0 := by
    intro he
    have he' : (oddAxis W.poly).eval (W.atNode false i) ≠ 0 := (W.weak_odd false i).ne_zero
    simp [he] at he'
  have hg : (oddAxis W.poly).eval x ≠ 0 := by
    let r : Fin 3 → ℝ := ![R.root 0,R.root 2,R.root 4]
    have hm : StrictMono r := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      fin_cases j
      · exact R.mono (show (0 : Fin 6) < 2 by decide)
      · exact R.mono (show (2 : Fin 6) < 4 by decide)
    have hz : ∀ j, (oddAxis W.poly).eval (r j) = 0 := by
      intro j
      fin_cases j
      · exact R.odd_zero 0 rfl
      · exact R.odd_zero 2 rfl
      · exact R.odd_zero 4 rfl
    rw [factor_of_distinct_roots hn (oddAxis_degree_le (natDegree_numeratorPoly_le _))
      _ hm.injective hz,eval_mul,eval_C,eval_prod]
    apply mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (lt_of_lt_of_le h (hm.monotone (Fin.zero_le j))).ne
  have hH : (H K false o).eval x ≠ 0 := by
    rw [W.odd_factor]
    have hx (j : Fin 7) (hj : 0 < j.val) : x < W.band false j o := by
      apply W.band_lt
      fin_cases j <;> cases o <;> first | decide | contradiction
    exact mul_ne_zero (neg_ne_zero.mpr (H_top K false W.stable o).ne)
      (mul_ne_zero (mul_ne_zero (sub_pos.mpr (hx 1 (by decide))).ne'
        (sub_pos.mpr (hx 3 (by decide))).ne') (sub_pos.mpr (hx 5 (by decide))).ne')
  apply lt_of_le_of_ne (R.low_nonneg o (W.band_pos _ _ _))
  rw [lowSheet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,W.band_even_zero _ _ _ rfl,
    mul_zero,sub_zero]
  exact (mul_ne_zero (inv_ne_zero R.leading.ne') (mul_ne_zero hg hH)).symm

end
end SPR.N8.Witness.OneEnd
