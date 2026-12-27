import SPR.N9.LastHermite.Factor
import SPR.N9.TerminalGap.Quadratic

/-!
# The terminal disjunction without either unknown shape

Two interior zeros against one quadratic and one ordinary quartic
imply an inequality in the marked points and weak roots alone.
-/
namespace SPR.N9.LastHermite
noncomputable section
open Set Polynomial SPR.N8 Topology Filter FreePin.Layout
variable {a b c d j m k p q t : ℝ} {L W : ℝ[X]} {f g : ℝ → ℝ}

def Touch (L : ℝ[X]) (f g : ℝ → ℝ) (p : ℝ) : Prop :=
  L.eval p = f p * g p ∧ ∀ᶠ t in 𝓝 p, f t * g t ≤ L.eval t

theorem Touch.derivative {u v : ℝ} (h : Touch L f g p)
    (hu : HasDerivAt f u p) (hv : HasDerivAt g v p) :
    L.derivative.eval p = u * g p + f p * v := by
  have hm : IsLocalMin (fun t => L.eval t - f t * g t) p := by
    filter_upwards [h.2] with t ht
    change L.eval p - f p * g p ≤ L.eval t - f t * g t
    rw [h.1, sub_self]
    exact sub_nonneg.mpr ht
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((L.hasDerivAt p).sub (hu.mul hv)))

/-- Cost of the double pole, or strict growth after dividing by the line t - b. -/
def Test (b c d j m p q : ℝ) : Prop :=
  simple c d j m ≤ 2 * double c d j m * (1 / (p - m) + 1 / (q - m)) ∨
  cubic c d j m p < (p - b) * change c d j m p

theorem necessary (hw : Middle.Width W) (hl : L.natDegree ≤ 2)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdm : d < m) (hmj : m < j) (hp : j < p) (hq : p < q) (hk : 0 < k)
    (ep : Touch L (cubic c d j m) (weight a b k W) p)
    (eq : Touch L (cubic c d j m) (weight a b k W) q) :
    Test b c d j m p q := by
  have hb := ha.trans hab
  have hm := hmj.trans hp
  have hd := hdm.trans hm
  have hc := hcd.trans hd
  have h₁ := hbc.trans hc
  have h₂ := h₁.trans hq
  obtain ⟨f, hf, ef⟩ := strip (s := -q - 1) hw ha hab hk
  have dp := (weight_diff (k := k) (W := W) (hab.trans h₁) h₁).hasDerivAt
  have dq := (weight_diff (k := k) (W := W) (hab.trans h₂) h₂).hasDerivAt
  have he := restore hf (mul_nonneg hk.le (hw.coeff 4)) hb ef h₁ hq (by linarith only) dp dq
  have hv : 0 < double c d j m :=
    mul_pos (mul_pos (sub_pos.mpr hmj) (sub_pos.mpr (hcd.trans hdm))) (sub_pos.mpr hdm)
  apply or_iff_not_imp_left.mpr
  intro hn
  have hu := split (a := linear c d j m) (sub_pos.mpr hm)
    (sub_lt_sub_right hq m) hv (not_le.mp hn)
  rw [sub_sub_sub_cancel_right] at hu
  refine rule he h₁ hq ?_ ?_ ?_ hu.1 hu.2
  · rw [cubic_eq hm]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hd)) (sub_pos.mpr hp))
      (pow_pos (sub_pos.mpr hm) _)
  · exact div_pos (mul_pos hk (hw.pos _ (hb.trans h₂)))
      (mul_pos (pow_pos (sub_pos.mpr (hab.trans h₂)) _) (pow_pos (sub_pos.mpr h₂) _))
  · change defect _ (cubic c d j m p * _) (change c d j m p * _ + cubic c d j m p * _)
      (cubic c d j m q * _) (change c d j m q * _ + cubic c d j m q * _) = 0
    rw [← ep.derivative (cubic_deriv hm) dp, ← eq.derivative (cubic_deriv (hm.trans hq)) dq,
      ← ep.1, ← eq.1]
    unfold defect
    linarith only [exact_quadratic hl p q, exact_quadratic hl q p]

end
end SPR.N9.LastHermite
