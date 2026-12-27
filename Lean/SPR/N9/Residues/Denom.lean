import SPR.N9.Residues.Both
import SPR.N9.Residues.Jet

/-!
# The exact common denominator and its logarithmic derivative
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

open Tilt

def burden (t : ℝ) :=
  rate t L.u + (rate t L.ξ + (rate t L.i + (rate t L.v + (rate t L.f + (rate t L.B +
    (rate t L.g + (rate t L.w + (rate t L.γ + (rate t L.N + (rate t L.y +
      (rate t L.m + (rate t L.n + rate t L.q))))))))))))

theorem slot_sum (t : ℝ) : ∑ i, rate t (L.slots i) = L.burden t := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

theorem slot_value {t : ℝ} (h : t ≤ L.b) : 0 < (nodeProduct L.slots).eval t := by
  rw [eval_nodeProduct]
  have hp : 0 < ∏ i, (L.slots i - t) :=
    Finset.prod_pos fun i _ => sub_pos.mpr (h.trans_lt (L.slot_right i))
  simp_rw [← neg_sub _ t]
  rw [Finset.prod_neg,Finset.card_univ,Fintype.card_fin,show (-1 : ℝ)^14 = 1 by norm_num,one_mul]
  exact hp

theorem slot_jet {t : ℝ} (h : t ≤ L.b) : Jet (nodeProduct L.slots) t (-L.burden t) := by
  refine ⟨(L.slot_value h).ne',?_⟩
  have he : (nodeProduct L.slots).derivative = ∑ j, nodeOmit L.slots j := by
    unfold nodeProduct nodeOmit
    rw [derivative_prod_finset]
    simp
  rw [he,eval_finsetSum,← L.slot_sum,← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← nodeOmit_factor L.slots j,eval_mul,eval_sub,eval_X,eval_C,
    ← neg_sub (L.slots j) t,← mul_assoc,neg_mul_neg,rate,
    one_div_mul_cancel (sub_pos.mpr (h.trans_lt (L.slot_right j))).ne',one_mul]

theorem dpos {t : ℝ} (ht : 0 < t) (hb : t ≤ L.b) : 0 < L.denom.eval t := by
  rw [denom,eval_mul,eval_X]
  exact mul_pos ht (L.slot_value hb)

theorem djet {t : ℝ} (ht : 0 < t) (hb : t ≤ L.b) :
    Jet L.denom t (1 / t - L.burden t) :=
  (Jet.at_X ht).mul (L.slot_jet hb)

theorem ep : 0 < L.extended.eval L.a := by
  rw [extended,eval_mul,eval_mul,eval_mul,eval_X,eval_sub,eval_X,eval_C,
    eval_sub,eval_X,eval_C,← mul_assoc (L.a - L.ρ)]
  exact mul_pos L.ap (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr L.aρ) (sub_neg.mpr L.ab))
    (L.slot_value L.ab.le))

theorem ejet : Jet L.extended L.a
    (1 / L.a - rate L.a L.ρ - rate L.a L.b - L.burden L.a) := by
  have hg := (Jet.at_X L.ap).mul ((Jet.line L.aρ.ne).mul
    ((Jet.line L.ab.ne).mul (L.slot_jet L.ab.le)))
  convert! hg using 1
  rw [rate,rate,← neg_sub L.ρ L.a,← neg_sub L.b L.a,div_neg,div_neg]
  ring

end Row
end
end SPR.N9.Residues
