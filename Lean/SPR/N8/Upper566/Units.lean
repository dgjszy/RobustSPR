import SPR.N8.Upper566.Axes

/-!
# Even and odd scales for a common physical reading
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {t a b w v x m p q : Fin W.chart.rows}
  (R : W.Regular) (H : Pattern W.chart W.left W.right t a b w v x m p q)

open Lower44 Five

variable (L : Twin.Pair)

theorem lead (W : Witness K) (e : Bool) : evenScale W * (E K false e).leadingCoeff =
    scale W false := by
  cases e
  · rfl
  · rw [Bridge112.direct_top W]
    rfl

def γ (W : Witness K) := oddScale W / scale W false

def gain (W : Witness K) (e : Bool) := γ W * -(View.H K false e).coeff 3

def read : Reading := by
  have hs := (amplitudes R H).2.1
  have hg : 0 < γ W := div_pos (odd R H).1 hs
  have hp (e : Bool) := mul_pos hg (neg_pos.mpr (H_top K false W.stable e))
  exact ⟨place R H, L, gain W false, gain W true, ev false (evenWidth K), D K false,
    evenScale W / scale W false, γ W, hp false, hp true, div_pos (amplitudes R H).1 hs, hg,
    W.even_width false, W.odd_width false, evenWidth_degree K, D_degree K false⟩

theorem ratio : scale W false * (read R H L).e = evenScale W :=
  mul_div_cancel₀ _ (amplitudes R H).2.1.ne'

theorem axis (z : ℝ) : z * (od false (oddAxis W.poly)).eval z =
    scale W false * (read R H L).o * (read R H L).T z := by
  rw [(odd R H).2]
  change _ = scale W false * (oddScale W / scale W false) * (place R H).T z
  rw [mul_div_cancel₀ _ (amplitudes R H).2.1.ne']

theorem oddLow (z : ℝ) :
    (read R H L).o * (View.H K false false).eval z = (read R H L).g * (read R H L).lowerOdd z := by
  rw [W.odd_factor, ← mul_assoc]
  rfl

theorem oddHigh (z : ℝ) :
    (read R H L).o * (View.H K false true).eval z = (read R H L).G * (read R H L).upperOdd z := by
  rw [W.odd_factor, ← mul_assoc]
  rfl

theorem oddGap (z : ℝ) :
    (read R H L).G * (read R H L).upperOdd z - (read R H L).g * (read R H L).lowerOdd z =
      (read R H L).gap z := by
  rw [← oddHigh, ← oddLow, ← mul_sub, eval_gap]
  rfl

theorem evenAt (e : Bool) (z : ℝ) :
    (read R H L).e * (E K false e).eval z = trueE W false e z := by
  rw [value W, ← mul_assoc]
  apply mul_left_cancel₀ (amplitudes R H).2.1.ne'
  rw [← mul_assoc, ← mul_assoc, ratio, lead]

theorem evenGap (z : ℝ) :
    (read R H L).hi z - (read R H L).lo z = (read R H L).width z := by
  change trueE W false true z - trueE W false false z = _
  rw [← evenAt R H L, ← evenAt R H L, ← mul_sub, ← eval_sub, even_gap]
  rfl

end
end SPR.N8.Upper566
