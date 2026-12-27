import SPR.N9.Quartet.Layout

/-!
# The linear and quintic remainders of the same two corners
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem leading : L.S.coeff 9 = 1 := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (L.ok.deg false) (L.ok.edge false false))
  rw [S,Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4 + 4 < 9)),
    zero_add,mul_assoc,coeff_X_mul,coeff_mul_add_eq_of_natDegree_le (L.ok.deg true)
      (L.ok.edge true false),L.weak,L.monic,mul_one]

def core (g t : ℝ) := (t - L.τ) ^ 2 * (t + g) * (L.w - t) ^ 2

theorem saturated : ∃ g, 0 < g ∧ ∀ t, L.S.eval t = L.V t ^ 2 * L.core g t := by
  obtain ⟨q,he,hq,ht⟩ := Relay.regular (L.ok.sheet false false) L.τp L.τx L.xy L.yw
    (L.first.zero _ _ (by decide) (by decide)) (L.b₁.zero _ _ (by decide) (by decide))
    (L.b₂.zero _ _ (by decide) (by decide)) (L.last.zero _ _ (by decide) (by decide))
  have hh : 0 < (L.D.Q false false).eval 0 := by
    simp only [Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
    exact mul_pos (L.ok.start _) (L.ok.initial _ _)
  rw [he,eval_mul,eval_pow,← coeff_zero_eq_eval_zero (p := q)] at hh
  refine ⟨q.coeff 0,pos_of_mul_pos_right hh (sq_nonneg _),fun t ↦ ?_⟩
  conv => lhs; rw [S,he,eq_X_add_C_of_natDegree_le_one hq,← ht,L.leading]
  rw [eval_mul,eval_pow,eval_add,eval_mul,eval_C,eval_X,eval_C]
  unfold Relay.quad V core
  rw [eval_mul,eval_mul,eval_mul]
  have ev (a : ℝ) : (X-C a).eval t = t-a := by rw [eval_sub, eval_X,eval_C]
  rw [ev,ev,ev,ev,one_mul,show (L.w-t)^2 = (t-L.w)^2 by ring]
  exact (show ∀ a b c d k : ℝ, (a*b*c*d)^2*k = (b*c)^2*(a^2*k*d^2) from
    fun _ _ _ _ _ ↦ by ring) _ _ _ _ _

open SPR.General.RadiusBound

theorem quotient : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ t, L.Q.eval t = L.U t ^ 2 * f t := by
  have hr : StrictMono ![L.u,L.v] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact L.uv
  have hp (i : Fin 2) : 0 < ![L.u,L.v] i :=
    L.up.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 2) : L.Q.eval (![L.u,L.v] i) = 0 := by
    fin_cases i
    · exact L.a₁.zero _ _ (by decide) (by decide)
    exact L.a₂.zero _ _ (by decide) (by decide)
  obtain ⟨q,hq,_⟩ := Sheet.divide (m := 5) (L.ok.sheet false true) hr.injective hp hz
  refine ⟨fun t ↦ q.eval t,q.continuous,fun t ↦ ?_⟩
  simp [Q,hq,eval_nodeProduct,Fin.prod_univ_two,U]

theorem weak_even (t : ℝ) : (L.D.P false).eval t = L.X₀ t := by
  rw [L.ok.weak_eval,L.weak,one_mul]
  rfl

theorem weak_odd (t : ℝ) : t * (L.D.P true).eval t = L.T t := by
  rw [L.ok.weak_eval,L.weak,one_mul,←mul_assoc,←mul_assoc,←mul_assoc]
  rfl

theorem row (e o : Bool) (t : ℝ) : (L.D.Q e o).eval t =
    L.X₀ t * (L.D.A false e).eval t + L.T t * (L.D.A true o).eval t := by
  simp only [Data.Q,eval_add,eval_mul,eval_X,L.weak_even,L.weak_odd]

theorem gap (t : ℝ) : L.Q.eval t = L.S.eval t + L.T t * L.W.eval t := by
  rw [Q,S,L.row,L.row,W,Data.W,eval_sub]
  ring

theorem widths : L.W.natDegree ≤ 4 :=
  (natDegree_sub_le ..).trans (max_le (L.ok.edge true true) (L.ok.edge true false))

theorem positive {t : ℝ} (ht : 0 < t) : 0 < L.W.eval t := L.ok.pos true t ht

end Frame

end
end SPR.N9.Quartet

