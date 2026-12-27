import SPR.N8.Twin.Fourth
import SPR.N8.Twin.EvenWidth
import SPR.N8.Twin.Coefficients

/-!
# The two highest coefficients at the adjacent corners
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Neighbour

variable {S Q : ℝ[X]} {P : Data S Q} (F : Neighbour P)

theorem links (P : Data S Q) :
    Q.coeff 8 + P.p * P.E.coeff 4 = S.coeff 8 ∧
    Q.coeff 7 + P.p * (P.E.coeff 3 - (P.r + P.s + P.h + P.l) * P.E.coeff 4) = S.coeff 7 :=
  width_coeff P.ew.degree P.gap

theorem lead (P : Data S Q) : Q.coeff 8 = P.p * P.f * (1 - P.e 4) := by
  have hh := (links P).1
  have hf := P.fp
  rw [Data.e]
  field_simp
  linarith only [hh,P.top_eq]

theorem weight (P : Data S Q) : 0 < 1 - P.e 4 :=
  pos_of_mul_pos_right ((lead P) ▸ P.qtop) (mul_pos P.pp P.fp).le

theorem identity :
    (1 - P.e 4) * (F.L.m + F.M.m + P.x + P.y) =
      P.A.m + P.B.m + P.u + P.v + (P.e 3 - P.e 4 * (P.r + P.s + P.h + P.l)) / 2 := by
  have he := (links P).2
  rw [coefficient F.L F.M P.x P.y F.fact,coefficient P.A P.B P.u P.v P.fact,
    lead P,P.top_eq] at he
  have hh (i) : P.E.coeff i = P.f*P.e i := by
    rw [Data.e,mul_div_cancel₀ _ P.fp.ne']
  rw [hh 3,hh 4] at he
  apply mul_left_cancel₀ (mul_pos P.pp P.fp).ne'
  linarith only [he]

theorem l_bound (P : Data S Q) : P.B.m < P.l := by
  linarith only [P.falls.center P.xy P.yg P.gj P.xp,P.gj,P.jl]

theorem coefficient_cost (P : Data S Q) :
    2 * P.B.m + 4 * P.x + 2 * P.u - 4 * P.Δ - (P.r + P.s + P.h + P.l) < 5 * P.k + P.W := by
  linarith only [l_bound P,P.xk,P.us,P.sh,P.delta_pos,P.rp,P.WL,P.ck]

theorem relocation : (1 - P.e 4) * (F.L.m - P.u + 2 * P.Δ) <
    P.a - P.u + P.Δ + P.move F.M.m + (P.e 3 + P.e 4 * (5 * P.k + P.W)) / 2 := by
  have h := mul_le_mul_of_nonneg_left (coefficient_cost P).le (P.en 4)
  have hm : (1-P.e 4)*(P.B.m-F.M.m) ≤ P.move F.M.m :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) (weight P).le).trans
      (mul_le_of_le_one_left (le_max_left _ _) (sub_le_self _ (P.en 4)))
  have ht := mul_pos (weight P) (sub_pos.mpr P.xy)
  unfold Data.Δ at h ⊢
  linarith only [h,hm,ht,P.early,F.identity]

/-- The remaining quadratic is early by more than twice the sum of the two gaps. -/
theorem early : 2 * P.Δ < P.u - F.L.m := by
  have h := P.price F.late
  have hh := F.relocation
  unfold Data.allowance at h
  have hd : P.Δ < 2*P.k-P.u-P.v := by unfold Data.Δ; linarith only [P.xk]
  have hc : (1-P.e 4)*(F.L.m-P.u+2*P.Δ) < 0 := by
    linarith only [hh,h,hd,P.width_charge]
  linarith only [neg_of_mul_neg_right hc (weight P).le]

end Neighbour

end
end SPR.N8.Twin
