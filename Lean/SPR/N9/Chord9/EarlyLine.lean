import SPR.N9.Chord9.EarlyPay

/-!
# A line bounding the weak pole using the two early prices

Keep the true shifted charges at both early points. Adding their bounds
eliminates the first weak root from the expressions beside those charges.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

variable (M : Face)

def factor (t : ℝ) :=
  fee M t * (l M - t) * (η M - t) * (I M - t) * (k M - t)

def denA (t : ℝ) :=
  (s M - t) * (h M - t) * (E M).κ * (z M - t) * (K M - t) * (N M - t)

def denB (t : ℝ) :=
  (s M - t) * (h M - t) * (R M - t) * (P M - t) * (γ M - t)

def A := factor M (a M) * (E M).μ * (δ M - a M) / denA M (a M)
def B := factor M (b M) * b M / denB M (b M)

theorem factor_pos {t : ℝ} (h₀ : 0 ≤ t) (ht : t ≤ b M) : 0 < factor M t := by
  have hz := ht.trans_lt (bz M)
  have hf := (inv_pos M).trans (fee_gt M h₀ hz)
  have hl := sub_pos.mpr (hz.trans (zl M))
  have he := sub_pos.mpr (ht.trans_lt ((bR M).trans (Rη M)))
  have hi := sub_pos.mpr (hz.trans (zI M))
  exact mul_pos (mul_pos (mul_pos (mul_pos hf hl) he) hi) (sub_pos.mpr (small M hz))

theorem b_s : b M < s M := (bc M).trans ((cP M).trans ((Pu M).trans (us M)))
theorem b_h : b M < h M := (bz M).trans ((zl M).trans (lh M))

theorem denA_pos : 0 < denA M (a M) := by
  have ha := ab M
  have hz := ha.trans (bz M)
  have hk := hz.trans (E M).ik
  have hn := hk.trans ((E M).kg.trans ((E M).gd.trans (E M).dn))
  have ht := mul_pos (sub_pos.mpr (ha.trans (b_s M))) (sub_pos.mpr (ha.trans (b_h M)))
  exact mul_pos (mul_pos (mul_pos (mul_pos ht (E M).κp)
    (sub_pos.mpr hz)) (sub_pos.mpr hk)) (sub_pos.mpr hn)

theorem denB_pos : 0 < denB M (b M) := by
  have hp := (bR M).trans (E M).rs
  have hg := (bz M).trans ((E M).ik.trans (E M).kg)
  exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (b_s M)) (sub_pos.mpr (b_h M)))
    (sub_pos.mpr (bR M))) (sub_pos.mpr hp)) (sub_pos.mpr hg)

theorem Ap : 0 < A M :=
  div_pos (mul_pos (mul_pos (factor_pos M M.init (ab M).le) (E M).μp)
    (sub_pos.mpr (ltδ M ((ab M).trans (bz M))))) (denA_pos M)

theorem Bp : 0 < B M :=
  div_pos (mul_pos (factor_pos M (tp M 1 (by decide)).le le_rfl)
    (tp M 1 (by decide))) (denB_pos M)

theorem below : A M * (c M - a M) < r M - a M := by
  rw [A,div_mul_eq_mul_div,div_lt_iff₀ (denA_pos M)]
  simpa only [factor,denA,atA,core,mul_assoc,mul_left_comm,mul_comm] using pay_a M

theorem above : B M * (c M - b M) < b M - r M := by
  rw [B,div_mul_eq_mul_div,div_lt_iff₀ (denB_pos M)]
  simpa only [factor,denB,atB,core,mul_assoc,mul_left_comm,mul_comm] using pay_b M

theorem A_lt : A M < 1 := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ((ab M).trans (bc M))).le
  rw [one_mul]
  exact (below M).trans (sub_lt_sub_right (rc M) _)

/-- This line is strictly negative at the common pole and has positive slope. -/
def line (t : ℝ) := A M * (t - a M) + B M * (t - b M) - (b M - a M)

theorem line_neg : line M (c M) < 0 := by
  unfold line
  linarith only [below M,above M]

theorem line_mono : StrictMono (line M) := by
  intro x y hxy
  exact sub_lt_sub_right (add_lt_add
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (Ap M))
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (Bp M))) _

end SPR.N9.Chord9.Free
end
