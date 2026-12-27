import SPR.N9.WindowProof.Third

/-!
# Returning the affine third test to t and s

If the upper endpoint for e is one, the rounded lower quotient is
zero. The proof never divides by this endpoint distance.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}

structure Lower (l : WindowCalc.Low) (v : Data9) : Prop where
  w : v.U ≤ val l.w
  wu : val l.w ≤ 1
  cMax : v.c ≤ val l.c
  W : v.W ≤ val l.W
  Wdisc : W₁ v ≤ val l.W₁
  t : val l.t ≤ v.t
  sm : val l.sm ≤ v.s

theorem addend (f : Ready c v) :
    val (divD (c.p - c.E) (scale - c.E)) ≤ (v.P - v.e) / (1 - v.e) := by
  have he := sub_pos.mpr v.eu
  have hp := div_pos (sub_pos.mpr v.eP) he
  apply down hp.le
  apply clip (mul_nonneg hp.le (nn _))
  rw [div_mul_eq_mul_div,le_div_iff₀ he,sub,unit,max_eq_right (sub_nonneg.mpr f.Eu)]
  linarith only [mul_le_mul_of_nonneg_right f.p.le he.le,
    mul_le_mul_of_nonneg_right f.E (sub_pos.mpr v.Pu).le]

theorem t_le (f : Ready c v) (w : Valid s v) {r : ℕ} (hr : val r ≤ paid v) :
    val (hi s.t (r + divD (c.p - c.E) (scale - c.E))) ≤ v.t := by
  apply lower_hi w.t
  apply (addL hr (addend f)).trans_eq
  rw [paid,← add_div,LowWindow.Chart.t]
  ring

theorem s_le (f : Ready c v) (w : Valid s v) {r t : ℕ} (hr : val r ≤ paid v)
    (ht : val t ≤ v.t) :
    val (hi s.sm (hi (c.e + mulD (scale - c.e) t) (c.p + mulD (scale - c.E) r))) ≤ v.s := by
  apply lower_hi w.sm
  apply lower_hi
  · have hc := prod_lower (diff_lower unit.le (le_refl (val c.e)) (f.e.trans v.eu).le) ht
    rw [sum]
    linarith only [hc,v.low,mul_le_mul_of_nonneg_right f.e.le (sub_pos.mpr v.tu).le]
  apply (addL f.p.le (prod_lower (diff_lower unit.le f.E v.eu.le) hr)).trans_eq
  rw [paid,mul_div_cancel₀ _ (sub_pos.mpr v.eu).ne']
  ring

theorem lower (f : Ready c v) (w : Valid s v) (h : Laws v)
    (hu : Higher u v) : Lower (low c s u) v := by
  have ha := upperU_le f w h hu
  have hb := upperU_one c w u
  have hj := upperC_le f w ha
  have he : val (upperC c s (upperU c s u)) ≤ 1 := by
    rw [upperC,small,small]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans f.Pu)
  have hw := weak_le f w h hu hj he
  have hr := lowerThird_le f w hu h ha hb
  have ht := t_le f w hr
  exact ⟨ha,hb,hj,hw,discounted_le f w hj hw,ht,s_le f w hr ht⟩

end SPR.N9.WindowProof
end
