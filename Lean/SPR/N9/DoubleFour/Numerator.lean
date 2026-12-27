import Mathlib.Tactic

/-!
# A single two-variable certificate for the middle range
-/

namespace SPR.N9.DoubleFour

noncomputable section


def fee (t : ℝ) := 10/3*t^2+9/16*(1-t)^2
def balance (p r k : ℝ) := 1-2*r/((1+r)*(1+k*p*r))-2*p*r/((1+p*r)*(1+k*r))

private def positiveSum (x y : ℝ) :=
    (3920*y^6+27400*y^5+60349*y^4+43672*y^3+27268*y^2+85456*y+71552) +
    x*(16544*y^6+119756*y^5+318937*y^4+438723*y^3+468074*y^2+460120*y+223792) +
    x^2*(27408*y^6+200484*y^5+557772*y^4+805260*y^3+740952*y^2+481596*y+161208) +
    x^3*(22592*y^6+165232*y^5+455128*y^4+621292*y^3+461128*y^2+188284*y+35960) +
    x^4*(9536*y^6+69632*y^5+187804*y^4+242700*y^3+154556*y^2+41284*y+1720) +
    x^5*(1728*y^6+12528*y^5+32832*y^4+40608*y^3+24192*y^2+5616*y)

set_option maxHeartbeats 2200000 in
-- Normalize the rational identity against the 41 positive terms in positiveSum.
private theorem certificate {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let p := 1/(1+x)
    let r := 1/(1+y)
    fee (1/(1+p+p*r)) < 9/4/p * balance p r (9/4) := by
  dsimp only
  have hp : 0 < positiveSum x y := by unfold positiveSum; positivity
  unfold fee balance
  field_simp
  unfold positiveSum at hp
  linarith only [hp]

theorem middle {p r k T : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1)
    (hk : 9 / 4 < k) (ht : 0 < T) (ht' : T * (1 + p + p * r) < 1) :
    fee T < k/p * balance p r k := by
  have h₀ := certificate (sub_nonneg.mpr (one_le_div hp |>.mpr hp'.le))
    (sub_nonneg.mpr (one_le_div hr |>.mpr hr'.le))
  dsimp only at h₀
  rw [show 1+(1/p-1) = 1/p by ring,show 1+(1/r-1) = 1/r by ring,
    one_div_one_div,one_div_one_div] at h₀
  let h := 1/(1+p+p*r)
  have h₁ : T < h := (lt_div_iff₀ (by positivity)).mpr ht'
  have h₂ : 1/3 ≤ h := by
    unfold h
    gcongr
    linarith only [hp',mul_lt_of_lt_one_right hp hr']
  have h₃ : fee T < fee h := by
    unfold fee
    linarith only [mul_pos (sub_pos.mpr h₁)
      (show 0 < 187*(h+T)-54 by linarith only [h₂,ht])]
  have h₄ : 0 < balance p r (9/4) := by
    have hh : 0 < fee h := by unfold fee; have : 0 < h := ht.trans h₁; positivity
    exact pos_of_mul_pos_right (hh.trans h₀) (by positivity)
  refine (h₃.trans h₀).trans_le ?_
  apply mul_le_mul (by gcongr) _ h₄.le (div_nonneg (by linarith) hp.le)
  unfold balance
  gcongr

end
end SPR.N9.DoubleFour

