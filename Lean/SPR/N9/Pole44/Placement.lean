import SPR.N9.Pole44.Roots

/-!
# Reading at the upper even scale in both orientations
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

open Bridge112

def place : Positions :=
  ⟨C.bands,C.w,C.cw,C.ws,C.wξ.trans C.ξπ,C.gain true,C.gp true⟩

theorem price : 1 < C.place.price := by
  apply C.place.first_ratio
  have he (x : ℝ) : (C.F false).eval x = -(C.lead true false * C.place.low x) := by
    rw [C.lower_F,Lower44.quartic,Positions.low]
    change _ = -(C.lead true false * ((x-C.α)*(C.i-x)*(C.k-x)*(C.n-x)))
    ring
  have h := C.lowRise C.ab.le C.below_b
  rw [he,he,neg_lt_neg_iff] at h
  exact lt_of_mul_lt_mul_left h (C.lp _ _).le

theorem readT (t : ℝ) : C.place.T t = -t * TailPeak.core C.fiveLayout t := by
  change t*(C.d-t)*(C.j-t)*(t-C.c) = -t*((C.c-t)*(C.d-t)*(C.j-t))
  ring

theorem readH (t : ℝ) : C.place.H t =
    C.gain true * Lower44.cubic C.η C.β C.ν t := by
  change C.gain true * (C.β-t)*(C.ν-t)*(C.η-t) = _
  unfold Lower44.cubic
  ring

def upper (t : ℝ) := (t-C.ρ)*(t-C.π)*(C.γ-t)*(C.δ-t)

theorem readF (t : ℝ) : (C.F true).eval t = C.lead true true * C.upper t := by
  rw [C.evalF1,upper]
  ring

theorem readE (t : ℝ) : C.place.E t = C.fiveLayout.X t * C.upper t := by
  change (t-C.r)*(C.s-t)*(C.h-t)*(C.l-t)*(C.π-t)*(C.γ-t)*(C.δ-t)*(t-C.ρ) =
    (C.r-t)*(C.s-t)*(C.h-t)*(C.l-t)*C.upper t
  rw [← neg_sub C.r t,← neg_sub t C.π]
  simp only [neg_mul,mul_neg,neg_neg,upper,mul_assoc,mul_left_comm,mul_comm]

theorem upperSheet (t : ℝ) : (C.S true true).eval t =
    C.scale true * (C.place.E t - C.place.T t * C.place.H t) := by
  rw [C.read,C.readF,C.lower_J,C.readT,C.readH,C.readE,gain]
  have he := C.cancelC true
  unfold scale at *
  linear_combination -(t*TailPeak.core C.fiveLayout t*C.lead false true*
    Lower44.cubic C.η C.β C.ν t)*he

def odd (t : ℝ) := C.cost true * C.W.eval t / t

theorem odd_eq {t : ℝ} (ht : 0 < t) : t * C.odd t = C.cost true * C.W.eval t :=
  mul_div_cancel₀ _ ht.ne'

theorem oddTerm {t : ℝ} (ht : 0 < t) :
    -(C.scale true * (C.place.T t * C.odd t)) =
      C.lo * TailPeak.core C.fiveLayout t * C.W.eval t := by
  rw [C.readT]
  linear_combination C.scale true * TailPeak.core C.fiveLayout t * C.odd_eq ht +
    TailPeak.core C.fiveLayout t * C.W.eval t * C.cancelC true

theorem upperFull {t : ℝ} (ht : 0 < t) :
    (C.S false true).eval t = C.scale true *
      (C.place.E t - C.place.T t * (C.place.H t + C.odd t)) := by
  rw [C.opposite,C.upperSheet]
  linear_combination -C.oddTerm ht +
    TailPeak.core C.fiveLayout t * C.W.eval t * C.cancelC false
end Chart
end
end SPR.N9.Pole44
