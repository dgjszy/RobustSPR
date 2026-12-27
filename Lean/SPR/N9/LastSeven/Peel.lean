import SPR.N9.LastSeven.Strict
import SPR.N9.Ratio.Residual

/-!
# A quadratic remaining after the three actual divided contacts
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

open Ratio

theorem sheet (e : Bool) : Sheet (M.reduced e) 8 :=
  ⟨natDegree_add_le_of_le (natDegree_mul_le.trans
    ((Nat.add_le_add (M.deg false) M.cubic).trans (by decide : 4+3≤8)))
    (natDegree_mul_le.trans (Nat.add_le_add (M.deg true) (M.edge true e))),
    M.divided e⟩

theorem coefficient : (M.reduced true).coeff 8 = M.σ := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (M.deg false) M.cubic)
  rw [reduced,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4+3<8)),
    zero_add,coeff_mul_add_eq_of_natDegree_le (M.deg true) (M.edge true true),M.monic,mul_one]

structure Residual (R : ℝ[X]) : Prop where
  bound : Sheet R 2
  top : R.coeff 2 = M.σ
  at_row : ∀ t, (M.reduced true).eval t = ((t-M.v)*(t-M.f)*(t-M.q))^2 * R.eval t

theorem obtain_quad : ∃ R, M.Residual R := by
  let a₀ : Fin 3 → ℝ := ![M.v,M.f,M.q]
  have hm : StrictMono a₀ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact M.vf
    exact M.fq
  have hp (i) : 0 < a₀ i := (M.pos 3 (by decide)).trans_le (hm.monotone (Fin.zero_le i))
  have hz (i) : (M.reduced true).eval (a₀ i) = 0 := by
    fin_cases i
    · exact Model.lower M 3 rfl
    · exact Model.lower M 4 rfl
    exact Model.lower M 9 rfl
  obtain ⟨R,hr,hd⟩ := Sheet.divide (m := 2) (M.sheet true) hm.injective hp hz
  refine ⟨R,hd,?_,?_⟩
  · have ht := M.coefficient
    have he : ((nodeProduct a₀)^2).natDegree = 6 := by
      rw [natDegree_pow,nodeProduct_degree,Fintype.card_fin]
    have hh := ((nodeProduct_monic a₀).pow 2).coeff_natDegree
    rw [he] at hh
    rw [hr,coeff_mul_add_eq_of_natDegree_le he.le hd.degree,hh,one_mul] at ht
    exact ht
  intro t
  simp [hr,eval_nodeProduct,Fin.prod_univ_three,a₀]

end
end SPR.N9.LastSeven.Face
