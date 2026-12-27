import SPR.N9.LateMirror.Odd
import SPR.N9.ArcPair.Physical

/-!
# Ordering the two normalized early products at the sixth and seventh cells
-/
namespace SPR.N9.Terminal.Frame
noncomputable section
open ArcPair Shift
variable (C : Frame)

def earlyLate (t : ℝ) :=
  (t - C.c) * (t - C.d) / ((t - C.r) * (t - C.s) * ((t - C.ρ) * (t - C.π)))

def upperLate :=
  C.earlyLate C.y * ((C.y - C.ω) * (C.y - C.η) * (C.y - C.k))

def lowerLate (t : ℝ) := ArcPair.weak C.c C.d C.r C.s t * lower C.ξ C.K C.ρ C.π t

theorem late_rc : C.r < C.c :=
  sub_lt_sub_right (C.ok.mono 2 3 (by decide) (by decide) (by decide)) _

theorem late_sd : C.s < C.d :=
  sub_lt_sub_right (C.ok.mono 4 5 (by decide) (by decide) (by decide)) _

theorem late_πK : C.π < C.K :=
  sub_lt_sub_right (C.ok.bands true true false false 1 2 (by decide)) _

theorem dy : C.d < C.y := C.dx.trans (C.xk.trans (C.kh.trans (C.hn.trans C.ny)))

theorem late_y_pos : 0 < C.y :=
  C.origin.trans (C.ωα.trans (C.αρ.trans (C.ρc.trans (C.cd.trans C.dy))))

theorem earlyLate_pos : 0 < C.earlyLate C.y := by
  have hc := C.cd.trans C.dy
  have hπ := C.late_πK.trans (C.Kv.trans (C.vd.trans C.dy))
  exact div_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr C.dy))
    (mul_pos (mul_pos (sub_pos.mpr (C.late_rc.trans hc)) (sub_pos.mpr (C.late_sd.trans C.dy)))
      (mul_pos (sub_pos.mpr (C.ρc.trans hc)) (sub_pos.mpr hπ)))

theorem upperLate_pos : 0 < C.upperLate := by
  have hη := C.ηξ.trans (C.ξπ.trans (C.late_πK.trans (C.Kv.trans (C.vd.trans C.dy))))
  have hω := C.ωα.trans (C.αρ.trans (C.ρη.trans hη))
  exact mul_pos C.earlyLate_pos (mul_pos (mul_pos (sub_pos.mpr hω) (sub_pos.mpr hη))
    (sub_pos.mpr (C.kh.trans (C.hn.trans C.ny))))

private theorem between {a b t u : ℝ} (hh : a < b) (ht : b < t) (hu : t < u) :
    (t - b) / (t - a) < (u - b) / (u - a) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hh.trans ht)) (sub_pos.mpr (hh.trans (ht.trans hu)))]
  linarith only [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hu)]

theorem late_rise : C.q * C.upperLate < C.y * C.lowerLate C.q := by
  have h := C.yj.trans (C.jp.trans (C.pN.trans (C.Nδ.trans C.δq)))
  have hc := C.cd.trans C.dy
  have hk := C.Kv.trans (C.vd.trans C.dy)
  have hp := C.late_πK.trans hk
  have hξ := C.ξπ.trans hp
  have hρ := C.ρη.trans C.ηξ
  let f := fun t => (t - C.c) / (t - C.r) * ((t - C.d) / (t - C.s)) *
    ((t - C.ξ) / (t - C.ρ)) * ((t - C.K) / (t - C.π))
  have inc {a b : ℝ} (he : a < b) (hf : b < C.y) :
      0 < (C.y - b) / (C.y - a) ∧ (C.y - b) / (C.y - a) < (C.q - b) / (C.q - a) :=
    ⟨div_pos (sub_pos.mpr hf) (sub_pos.mpr (he.trans hf)), between he hf h⟩
  have step {a b c d : ℝ} (h₁ : 0 < a ∧ a < b) (h₂ : 0 < c ∧ c < d) :
      0 < a * c ∧ a * c < b * d :=
    ⟨mul_pos h₁.1 h₂.1, mul_lt_mul h₁.2 h₂.2.le h₂.1 (h₁.1.trans h₁.2).le⟩
  have h₀ : f C.y < f C.q :=
    (step (step (step (inc C.late_rc hc) (inc C.late_sd C.dy)) (inc hρ hξ))
      (inc C.late_πK hk)).2
  have h₁ : C.earlyLate C.y * (C.y * (C.y - C.ξ) * (C.y - C.K)) = C.y * f C.y := by
    unfold earlyLate f
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have h₂ : C.lowerLate C.q = C.q * f C.q := by
    unfold lowerLate ArcPair.weak lower f
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have ht := (mul_lt_mul_of_pos_left C.odd_cubics C.earlyLate_pos).trans_eq h₁
  rw [h₂]
  unfold upperLate
  linarith only [mul_lt_mul_of_pos_left ht (C.late_y_pos.trans h),
    mul_lt_mul_of_pos_left h₀ (mul_pos C.late_y_pos (C.late_y_pos.trans h))]

end
end SPR.N9.Terminal.Frame
