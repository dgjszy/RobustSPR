import SPR.N9.TailQuad.Read

/-!
# Exact leading coefficient of the remaining quadratic
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

/-- One residual, with all three displayed squares removed. -/
structure Tail (L : ℝ[X]) : Prop where
  stripped : Peel M.upperSheet L M.low.t M.high.t M.six.t
  bound : Sheet L 2
  top : L.coeff 2 = M.hi * M.lead true true

theorem upper_top : M.upperSheet.coeff 8 = M.hi * M.lead true true := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add M.ok.lo (M.ok.deg false true))
  rw [upperSheet,Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt
    (hd.trans_lt (by decide : 3+4 < 8)),zero_add,
    coeff_mul_add_eq_of_natDegree_le M.ok.hi (M.ok.deg true true)]
  rfl

theorem obtain_tail : ∃ L, M.Tail L := by
  let f : Fin 3 → ℝ := ![M.low.t,M.high.t,M.six.t]
  have hm : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact M.order_ab
    exact M.order_by
  have hp (i) : 0 < f i := M.low.pos.trans_le (hm.monotone (Fin.zero_le i))
  have hz (i) : M.upperSheet.eval (f i) = 0 := by
    fin_cases i
    · exact M.low.zero true true (by decide) (by decide)
    · exact M.high.zero true true (by decide) (by decide)
    exact M.six.zero true true (by decide) (by decide)
  obtain ⟨L,hL,hd⟩ := Sheet.divide (m := 2) (M.ok.sheet true true) hm.injective hp hz
  refine ⟨L,⟨⟨hd.degree.trans (by decide),hd.nonneg⟩,hL,hz⟩,hd,?_⟩
  have ht := M.upper_top
  have he : ((nodeProduct f)^2).natDegree = 6 := by
    rw [natDegree_pow,nodeProduct_degree,Fintype.card_fin]
  have hh := ((nodeProduct_monic f).pow 2).coeff_natDegree
  rw [he] at hh
  rw [hL,coeff_mul_add_eq_of_natDegree_le he.le hd.degree,hh,one_mul] at ht
  exact ht

end
end SPR.N9.FreePin.Layout
