import SPR.N9.Quartet.RatioCost
import SPR.N9.Quartet.Growth

/-!
# Both transport bounds for the three low root ratios
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


open SPR.N8.Five (frac fracDerivative fracFront)

theorem fraction {a b : ℝ} (ha : a < b) (hb : b < L.x) :
    Growth L.m L.p (chi L) (frac a b) := by
  have hx := L.xy.trans L.ym
  have hm := (ha.trans hb).trans hx
  have hp := hm.trans L.mp
  have hc := fracFront L.mp (ha.trans hb) hx
  have hz := sub_pos.mpr ha
  have hf := div_pos hz (sq_pos_of_pos (sub_pos.mpr hm))
  have hv := sub_pos.mpr hm
  have hw := sub_pos.mpr hp
  have he : (L.m - a) / (L.p - a) * ((b - a) / (L.m - a) ^ 2) =
      frac a b L.p - frac a b L.m := by
    unfold frac
    field_simp
    linarith only [congrArg (fun x : ℝ => (b - a) * x) L.step]
  refine ⟨div_pos (sub_pos.mpr (hb.trans hx)) hv,
    sub_nonneg.mp (he ▸ mul_nonneg (div_pos hv hw).le hf.le : 0 ≤ frac a b L.p - frac a b L.m),
    _,_,fracDerivative hm b,fracDerivative hp b,hf.le,?_,?_⟩
  · exact ((mul_lt_mul_of_pos_right hc hf).trans_eq he).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (chip L).le hc.le 2) hf.le).trans ?_
  exact le_of_eq (by field_simp)

def inner (t : ℝ) := frac I.β L.u t ^ 2 * frac L.r L.v t * frac L.s L.v t
def gamma (t : ℝ) := I.inner t * frac 0 L.τ t ^ 2
def G (t : ℝ) := I.factor t * I.gamma t

theorem inside : Growth L.m L.p (chi L) I.inner :=
  (((fraction I.βu L.ux).square).mul (fraction L.rv L.vx)).mul (fraction L.sv L.vx)

theorem front_move : Growth L.m L.p (chi L) I.gamma :=
  I.inside.mul (fraction L.τp L.τx).square

theorem gm : 0 < I.G L.m :=
  mul_pos (I.factor_pos L.mpos (L.mp.trans L.pl)) I.front_move.1

theorem gp' : 0 < I.G L.p :=
  mul_pos (I.factor_pos L.pp L.pl) I.front_move.up.1

end Plot

end
end SPR.N9.Quartet

