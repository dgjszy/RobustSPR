import SPR.N9.Laurent.Curve
import SPR.N9.Laurent.Closed
import SPR.N9.Laurent.Height

/-!
# Pairing the exact same five nonnegative coefficients
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)

open Tail56.Price
open Tail56 (denom)

def bound := F.w / (F.z - F.w) - F.z / (1 - F.z)
def Admissible (k : ℝ) : Prop :=
  if F.fast then 0 ≤ k ∧ k ≤ 4 else F.bound < k ∧ k ≤ 3

theorem shares :
    (∀ i, 0 ≤ share F.E F.A.m i) ∧ (∑ i, share F.E F.A.m i) = 1 ∧
    (∑ i, share F.E F.A.m i * (i.val : ℝ)) = eta F := by
  have hm := F.A.pm'
  have hw := F.ew.pos _ hm
  obtain ⟨h₁,h₂⟩ := values F.ew.degree F.A.m
  refine ⟨fun i => div_nonneg
    (mul_nonneg (F.ew.coeff _) (pow_pos hm _).le) hw.le,?_,?_⟩
  · unfold share
    rw [← Finset.sum_div,h₁,div_self hw.ne']
  have hi (i : Fin 5) : (i.val : ℝ) = 4 - exponent i := by fin_cases i <;> norm_num [exponent]
  conv_lhs =>
    arg 2
    ext i
    rw [hi i]
  unfold share eta Middle.slope
  simp only [div_mul_eq_mul_div,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
    ← Finset.sum_mul,h₁,h₂]
  field_simp

theorem aggregate (k : ℝ)
    (hk : F.Admissible k) :
    0 ≤ ∑ i, share F.E F.A.m i * (Tail56.Price.A F.fast (z F) (w F) k i+
        height F * Tail56.Price.B F.fast (z F) (w F) k i) := by
  obtain ⟨ha,hr⟩ := closedPrice F.fast F.wp F.wz F.z1 hk
  obtain ⟨hu,ht,hm⟩ := shares F
  exact blend ha hr _ hu ht hm F.hp.le F.limit

def sum (b : Bool) (t c d : ℝ) :=
  ∑ i, Tail56.Price.coeff F.E i * reading b F.A.h F.A.l t c d i

theorem summed (b : Bool) (t c d : ℝ) :
    sum F b t c d = (t * F.E.derivative.eval t * (c * (t - F.A.h) * (F.A.l - t))+
      F.E.eval t * (-(↑(Tail56.pow b) : ℝ) * c * (t - F.A.h) * (F.A.l - t)-
        d * (t - F.A.h) * (F.A.l - t) + c * t * (F.A.l + F.A.h - 2 * t))) /
      (t * t ^ Tail56.pow b) := by
  obtain ⟨h₁,h₂⟩ := values F.ew.degree t
  rw [← h₁,← h₂,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold reading
  ring

theorem read (b : Bool) {t : ℝ} (ht : F.A.h < t)
    (hl : t < F.A.l) (c d : ℝ) :
    c * (test F b t * (1 / (t - F.A.h) + 1 / (t - F.A.l) + Middle.slope F.E t-↑(Tail56.pow b) / t))-
      d * test F b t / t = F.B.δ * sum F b t c d := by
  have hp := F.A.hpos.trans ht
  have hw := F.ew.pos _ hp
  have := sub_pos.mpr ht
  have := sub_pos.mpr hl
  rw [summed F b,← neg_sub F.A.l t,div_neg]
  unfold test Middle.slope
  rw [denom]
  field_simp
  ring

theorem conclusion (k : ℝ)
    (hk : F.Admissible k) :
    sum F F.fast F.A.p 1 (2 - k) ≤
      sum F F.fast F.A.m (Tail56.Price.left F.fast (z F) k) (right F.fast (z F) k) := by
  have hh := F.aggregate k hk
  have hf : 0 < Tail56.Price.factor F.fast F.A.m F.A.p F.A.h F.A.l := by
    have := F.A.pm'
    have := F.A.ppos
    have := F.A.lpos
    have := F.A.hpos
    have ht : 0 < 1 - F.A.m / F.A.p := sub_pos.mpr (z1 F)
    unfold Tail56.Price.factor
    positivity
  have hw := F.ew.pos _ F.A.pm'
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hf
  apply nonneg_of_mul_nonneg_left _ (inv_pos.mpr hw)
  rw [← div_eq_mul_inv]
  unfold sum
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
  apply hh.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  have ht := matching F.fast F.A.pm' F.A.mp F.A.hpos F.A.lpos k i
  unfold identity at ht
  unfold share height z w
  simp only [div_eq_mul_inv] at ht ⊢
  linear_combination -(Tail56.Price.coeff F.E i) * (F.E.eval F.A.m)⁻¹ * ht


end Frame

end
end SPR.N9.Laurent

