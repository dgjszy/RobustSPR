import SPR.N9.TerminalGap.Station
import SPR.N9.TerminalGap.Bound

/-!
# A necessary test for both terminal points to be near the weak root

The slope bound keeps the actual distances to the second and third
upper contacts until both stationarity equations have been subtracted.
-/
namespace SPR.N9.TerminalGap.Roots
noncomputable section

variable (R : Roots) {p q P Q A B U V k : ℝ}

theorem room (hj : R.j < p) (hpq : p < q) (h : R.Station p A U) (g : R.Station q B V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : V - U ≤ 3 * (q - p) / (p * q))
    (hp : 0 < P) (hq : 0 < Q) (hk : 0 < k)
    (hc : Q * (p - R.s) < P * (q - R.s))
    (he : Q = P + (q - p) * (P * A + (q - p) * k))
    (hf : P = Q - (q - p) * (Q * B - (q - p) * k))
    (hx : (p - R.j) * (q - R.j) ≤ (R.j - R.m) ^ 2) :
    charge p q R.j < 2 * charge p q R.m + 9 * charge p q R.s := by
  have hm := sub_pos.mpr R.mj
  have hs := sub_pos.mpr (R.sm.trans R.mj)
  have hh := sub_lt_sub_right hpq R.j
  have h₁ := R.floor hj hu h
  have h₂ := R.floor (hj.trans hpq) hv g
  have hb := bound (A := A) (B := B) (sub_pos.mpr hj) hh hs hm hx hp hq hk
  simp only [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hb
  have drop := hb hc he hf h₁ h₂
  have cost : (q-p) * (4 / ((p-R.s)*(q-R.s))) = 4 * ((q-p) * charge p q R.s) := by
    unfold charge
    ring
  rw [cost] at drop
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hpq).le
  linarith only [drop,R.difference hj hpq h g hw]

theorem first (hj : R.j < p) (hu : 0 ≤ U) (h : R.Station p A U)
    (hc : A < invAt p R.s) : R.j-R.m < 4*(p-R.j) := by
  have hm := R.mj.trans hj
  have hs := left R.sm hm
  have hf := R.floor hj hu h
  have e : 1/(p-R.j) < 5/(p-R.m) := by
    unfold invAt at hs hc
    simp only [div_eq_mul_inv] at hf hs hc ⊢
    linarith only [hf,hc,hs]
  rw [div_lt_div_iff₀ (sub_pos.mpr hj) (sub_pos.mpr hm)] at e
  linarith only [e]

end
end SPR.N9.TerminalGap.Roots
