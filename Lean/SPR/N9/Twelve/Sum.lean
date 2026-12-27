import SPR.N9.Twelve.Gaps

/-!
# The last root is retained exactly in the trace
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

theorem penultimate {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (nodeProduct x).coeff n = -∑ i, x i := by
  rw [nodeProduct,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
  induction n with
  | zero => simp
  | succ n ih =>
    let y (i : Fin (n + 1)) := x i.castSucc
    change (nodeProduct y * (X-C (x (Fin.last _)))).coeff (n + 1) = -((∑ i, y i) + _)
    have ht := (nodeProduct_monic y).coeff_natDegree
    rw [nodeProduct_degree,Fintype.card_fin] at ht
    have he : (nodeProduct y).coeff n = -∑ i, y i := by
      rw [nodeProduct,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
      exact ih y
    rw [mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,ht,he]
    ring

namespace Live
variable {D} (h : D.Live)
include h

theorem factor : (∀ t, D.comparison t = ∏ i, (t-h.atRoot i)) ∧
    ∑ i, h.atRoot i = D.tracePrice := by
  obtain ⟨p,hd,ht,hc,hv⟩ := D.traced
  have hz (i : Fin 12) : p.eval (h.atRoot i) = 0 := (hv _).trans (h.at_zero i)
  have hf := Shift.factor h.increasing.injective hd hz
  rw [ht,map_one,one_mul] at hf
  subst p
  refine ⟨?_,?_⟩
  · intro t
    simp only [← hv,nodeProduct,eval_prod,eval_sub,eval_X,eval_C]
  · exact neg_injective ((penultimate h.atRoot).symm.trans hc)

def last := h.atRoot 11
theorem left : D.δ < h.last := h.below 11
theorem right : h.last < D.n := h.above 11
theorem last_zero : D.comparison h.last = 0 := h.at_zero 11

theorem lower_sum :
    D.α+D.τ+D.a+D.η+D.b+D.π+D.d+D.x+D.k+D.z+D.m+h.last < D.tracePrice := by
  have he := h.factor.2
  rw [Fin.sum_univ_castSucc] at he
  have hs := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 11)).Nonempty)
    (fun i _ => h.below i.castSucc)
  rw [← he]
  refine lt_of_eq_of_lt ?_ (add_lt_add_left hs (h.atRoot (Fin.last 11)))
  simp only [Fin.sum_univ_succ]
  simp [pin,last,add_assoc]

end Live

end
end SPR.N9.Twelve.Frame
