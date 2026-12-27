import SPR.N9.PeakCone.Envelope
import SPR.N9.PeakCone.Multiplier

/-!
# The simultaneous first- and second-order inequalities at the peak
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

def m (i : Fin 5) : ℕ := 4-i.val
def n (i : Fin 4) : ℝ := (↑(3-i.val) : ℝ)

/-- Even and odd monomial masses at the very same peak, in ascending order. -/
structure Peak extends Params where
  g : ℝ
  k : ℝ
  δ : ℝ
  g0 : a+e < g
  k0 : 0 ≤ k
  k1 : k ≤ a-1
  δ0 : 0 ≤ δ
  δl : δ ≤ l
  r : Fin 5 → ℝ
  s : Fin 4 → ℝ
  r0 : ∀ i, 0 ≤ r i
  s0 : ∀ i, 0 ≤ s i
  V : Fin 5 → ℝ
  upper : ∀ i, V i ≤ m i*(m i+1-2*(a+e))/2 + (m i-e)*k
  α : ℝ
  U : ℝ
  α0 : 2*a < α
  U0 : a^2 < U

namespace Peak

variable (P : Peak)
def p := P.a + P.e
def D (i : Fin 5) := (m i : ℝ)+P.k-P.p
def T (i : Fin 5) (x : ℝ) := P.V i+x*P.D i
def v := 1 - ∑ i, P.s i
def basic (i : Fin 4) := n i*(P.g-(n i+1)/2)
def debt (i : Fin 4) := P.basic i + P.δ*(P.g-n i)
def Q := P.U + ∑ i, P.s i * P.debt i
def head (i : Fin 5) := P.g + P.l + P.D i

/-- Stationarity, value, curvature and the first probe. -/
structure AtPeak : Prop where
  value : ∑ i, P.r i < P.v
  first : P.α+P.l*P.v+∑ i, P.r i*P.D i = ∑ i, P.s i*(P.g-n i-P.δ)
  second : P.Q ≤ ∑ i, P.r i*P.T i P.l
  budget : ∑ i, P.r i*P.fee (m i) P.l ≤ 1

theorem p1 : 1 < P.p := lt_add_of_lt_of_nonneg P.a1 P.ep.le
theorem gp : 0 < P.g := zero_lt_one.trans (P.p1.trans P.g0)

theorem head_pos (i : Fin 5) : 0 < P.head i := by
  unfold head D
  linarith [P.lp,P.k0,show P.p < P.g from P.g0,Nat.cast_nonneg (α := ℝ) (m i)]

theorem vp (h : P.AtPeak) : 0 < P.v :=
  (Finset.sum_nonneg (fun i _ => P.r0 i)).trans_lt h.value

theorem head_cost (h : P.AtPeak) :
    ∑ i, P.r i*P.head i < P.g-2*P.a := by
  have hs : ∑ i, P.s i*(P.g-n i-P.δ) ≤ (1-P.v)*P.g := by
    rw [v,sub_sub_cancel,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.s0 i)
    have hn : 0 ≤ n i := by unfold n; positivity
    linarith [P.δ0]
  simp only [head,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  linarith [h.first,P.α0,mul_lt_mul_of_pos_right h.value (add_pos P.gp P.lp)]

theorem g2 (h : P.AtPeak) : 2 < P.g := by
  have := (Finset.sum_nonneg fun i _ => mul_nonneg (P.r0 i)
    (P.head_pos i).le).trans_lt (P.head_cost h)
  linarith [P.a1]

end Peak
end
end SPR.N9.PeakCone
