import SPR.N8.Middle.Spacing
import SPR.N8.ThreePairs.Quadratic

/-!
# Two normalized chords of the quadratic quotient

For a base point r to the left, the divided difference of L(t)/(t-r)
is a - L(r)/((u-r)(v-r)). This controls both earlier tangent slopes
when the later chord descends. At base zero it also propagates ascent
from the earlier to the later chord.
-/

namespace SPR.N8.Middle

open Polynomial Chord

noncomputable section

variable {L : ℝ[X]} (hd : L.natDegree ≤ 2) {r t u v p q : ℝ}

/-- Negative logarithmic derivative of L(t)/(t-r). -/
def loss (L : ℝ[X]) (r t : ℝ) := 1/(t-r) - slope L t

include hd in
private theorem chord (hu : r < u) (hv : r < v) :
    L.eval u / (u-r) - L.eval v / (v-r) =
      (v-u) * (L.eval r / ((u-r)*(v-r)) - L.coeff 2) := by
  have h₁ := sub_pos.mpr hu
  have h₂ := sub_pos.mpr hv
  field_simp
  rw [quadratic_eval hd r,quadratic_eval hd u,quadratic_eval hd v]
  ring

include hd in
private theorem tangent (hr : r < t) (hp : 0 < L.eval t) :
    loss L r t = (L.eval r / ((t-r)*(t-r)) - L.coeff 2) / (L.eval t / (t-r)) := by
  have h₁ := sub_pos.mpr hr
  unfold loss slope
  field_simp
  rw [quadratic_eval hd r,quadratic_eval hd t,quadratic_derivative hd t]
  ring

include hd in
theorem ascent (h : Early.Ray L) (hu : 0 < u) (huv : u < v) (hvp : v < p) (hpq : p < q)
    (he : L.eval u / u < L.eval v / v) : L.eval p / p < L.eval q / q := by
  have hv := hu.trans huv
  have hp := hv.trans hvp
  have hq := hp.trans hpq
  have hc := chord hd hu hv
  have hb := chord hd hp hq
  simp only [sub_zero] at hc hb
  have h₁ := neg_of_mul_neg_right (hc ▸ sub_neg.mpr he :
    (v-u) * (L.eval 0 / (u*v) - L.coeff 2) < 0) (sub_pos.mpr huv).le
  have h₂ : L.eval 0 / (p*q) ≤ L.eval 0 / (u*v) :=
    div_le_div_of_nonneg_left h.zero.le (by positivity)
      (mul_le_mul (huv.trans hvp).le (hvp.trans hpq).le hv.le hp.le)
  exact sub_neg.mp (hb.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hpq)
    (sub_neg.mpr (h₂.trans_lt (sub_neg.mp h₁)))))

theorem logarithmic {a b c d m z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hz : 0 < z)
    (h₁ : c ≤ m) (h₂ : m ≤ d) (h₃ : a - b = z * m) :
    c/b - d/a ≤ z * (d/a * (c/b)) := by
  field_simp
  have hm := hc.trans_le h₁
  linarith only [congrArg (fun x : ℝ ↦ c*x) h₃,
    mul_le_mul_of_nonneg_right (h₁.trans h₂) hb.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hc hz).le]


include hd in
/-- Descent on the late chord controls the two different tangencies. -/
theorem controlled (hr : 0 ≤ L.eval r) (hru : r < u) (huv : u < v)
    (hvp : v < p) (hpq : p < q) (hu : 0 < L.eval u) (hv : 0 < L.eval v)
    (he : L.eval q / (q - r) < L.eval p / (p - r)) :
    0 < loss L r u ∧ 0 < loss L r v ∧
      loss L r v - loss L r u ≤ (v-u) * (loss L r u * loss L r v) := by
  have hrv := hru.trans huv
  have hrp := hrv.trans hvp
  have h₁ := sub_pos.mpr hru
  have h₂ := sub_pos.mpr hrv
  have h₃ := sub_pos.mpr hrp
  have h₄ := sub_pos.mpr (hrp.trans hpq)
  have hc := chord hd hrp (hrp.trans hpq)
  have hl := (mul_pos_iff_of_pos_left (sub_pos.mpr hpq)).mp (hc ▸ sub_pos.mpr he)
  have h₅ : 0 < L.eval r / ((v-r)*(v-r)) - L.coeff 2 := by
    refine hl.trans_le (sub_le_sub ?_ (le_refl (L.coeff 2)))
    exact div_le_div_of_nonneg_left hr (by positivity)
      (mul_le_mul (sub_le_sub_right hvp.le _) (sub_le_sub_right (hvp.trans hpq).le _)
        h₂.le h₃.le)
  have h₆ : L.eval r / ((v-r)*(v-r)) ≤ L.eval r / ((u-r)*(v-r)) :=
    div_le_div_of_nonneg_left hr (by positivity)
      (mul_le_mul_of_nonneg_right (sub_le_sub_right huv.le _) h₂.le)
  have h₇ : L.eval r / ((u-r)*(v-r)) ≤ L.eval r / ((u-r)*(u-r)) :=
    div_le_div_of_nonneg_left hr (by positivity)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right huv.le _) h₁.le)
  have h₈ := sub_le_sub h₆ (le_refl (L.coeff 2))
  have h₉ := sub_le_sub h₇ (le_refl (L.coeff 2))
  rw [tangent hd hru hu,tangent hd hrv hv]
  exact ⟨div_pos (h₅.trans_le (h₈.trans h₉)) (div_pos hu h₁),div_pos h₅ (div_pos hv h₂),
    logarithmic (div_pos hu h₁) (div_pos hv h₂) h₅ (sub_pos.mpr huv) h₈ h₉ (chord hd hru hrv)⟩

end
end SPR.N8.Middle
