import SPR.N9.Twin66.Early
import SPR.N9.Quartet.Quintic

/-!
# Exact log slopes of both positive terms at the actual last sixth-band pin
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open SPR.N8.Five (frac)

def rate (I : Plot L) := 2*(1/(L.p-L.u)-1/(L.p-I.β)) +
  (1/(L.p-L.v)-1/(L.p-L.r)) + (1/(L.p-L.v)-1/(L.p-L.s))

def front (I : Plot L) := rate I + 2*(1/(L.p-L.τ)-1/L.p)
def clean (I : Plot L) := 1/(L.l-L.p)-1/(L.w-L.p)+2/(I.W-L.p)
def base (I : Plot L) := I.slope L.p + front I + 2*(I.e-I.q)
def back (F : Shape K) :=
  rate I - (3*(1/L.p)+ -(1/(L.l-L.p)) + 2*(-(1/(I.W-L.p)))) +
    (mean L.W L.p/L.p+F.rel)
def cap (L : Frame) := L.height L.p + (mean L.E L.p-3)/L.p

theorem frac_rate {a b : ℝ} (ha : a < b) (hb : b < L.p) :
    Rate L.p (frac a b) (1/(L.p-b)-1/(L.p-a)) :=
  divide (rise hb) (rise (ha.trans hb)) (sub_pos.mpr (ha.trans hb))

theorem inner_rate (I : Plot L) : Rate L.p I.inner (rate I) :=
  ((((frac_rate I.βu (L.uv.trans L.vp)).square).mul
    (frac_rate L.rv L.vp)).mul (frac_rate L.sv L.vp))

theorem gamma_rate (I : Plot L) : Rate L.p I.gamma (front I) := by
  simpa only [sub_zero,front, Plot.gamma] using!
    (inner_rate I).mul (frac_rate L.τp (L.τy.trans L.yp)).square

theorem main_rate (I : Plot L) :
    Rate L.p (fun t => I.G t*I.b t^2) (base I) :=
  ((I.factor_rate L.pp L.pl).mul (gamma_rate I)).mul I.b_rate.square

theorem back_rate (F : Shape K) : Rate L.p K.J (back F) := by
  have hh := divide (inner_rate I)
    (((Quartet.third (Quartet.unit L.pp)).mul (down L.pl)).mul (down I.pW).square)
    (mul_pos (mul_pos (pow_pos L.pp 3) (sub_pos.mpr L.pl)) (sq_pos_of_pos (sub_pos.mpr I.pW)))
  exact hh.mul ((L.price L.pp).mul F.c_rate)

end
end SPR.N9.Late66
