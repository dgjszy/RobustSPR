import SPR.N9.Ratio.Residual
import SPR.N9.Shift.Products

/-!
# The two quartics from adjacent corners

Each pair uses the two true roots on either side of its contact gap.
Take only the required square at each pin. Higher multiplicities and
any further zeros of the remaining factors are left in place.
-/
namespace SPR.N9.PinCone
noncomputable section
open Shift Polynomial Ratio SPR.General.RadiusBound

def square (a b t : ℝ) := ((t-a)*(t-b))^2

structure Pair (G J : ℝ[X]) (a b : ℝ) : Prop where
  sheet : Sheet J 4
  top : J.coeff 4 = G.coeff 8
  read : ∀ t, G.eval t = square a b t * J.eval t

variable {D : Data} {a b : ℝ} {G : ℝ[X]}

theorem pair (hg : Sheet G 8) (ha : 0 < a) (hb : a < b)
    (za : G.eval a = 0) (zb : G.eval b = 0) : ∃ J, Pair G J a b := by
  let u : Fin 2 → ℝ := ![a,b]
  have hm : StrictMono u := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact hb
  have hz : ∀ i, G.eval (u i) = 0 := by
    intro i
    fin_cases i
    · exact za
    exact zb
  have hp (i) : 0 < u i := ha.trans_le (hm.monotone (Fin.zero_le i))
  obtain ⟨J,hJ,hd⟩ := Sheet.divide (m := 4) hg hm.injective hp hz
  refine ⟨J,hd,?_,?_⟩
  · have he : ((nodeProduct u)^2).natDegree = 4 := by
      rw [natDegree_pow,nodeProduct_degree,Fintype.card_fin]
    have hh := ((nodeProduct_monic u).pow 2).coeff_natDegree
    rw [he] at hh
    rw [hJ,coeff_mul_add_eq_of_natDegree_le he.le hd.degree,hh,one_mul]
  · intro t
    rw [hJ,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_two]
    rfl

def price (D : Data) (b : Bool) := (D.P true).coeff 4 * (D.A true b).coeff 4

theorem top (h : D.Valid) (u v : Bool) : (D.Q u v).coeff 8 = price D v := h.lead_eq u v

theorem split (D : Data) (t : ℝ) :
    (D.Q false true).eval t = (D.P true).eval t * (D.W true).eval t +
      (D.Q false false).eval t := by
  simp only [Data.Q,Data.W,eval_add,eval_sub,eval_mul]
  ring

end
end SPR.N9.PinCone
