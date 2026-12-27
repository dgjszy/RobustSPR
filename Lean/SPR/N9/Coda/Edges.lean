import SPR.N9.Coda.Sheets

/-!
# First true odd edge and third weak odd edge in the same scale
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame
variable (L : Frame)

variable (A : L.Form)
theorem true_lower (t : ℝ) :
    -L.F.eval t = L.F.coeff 4*((t-L.α)*(t-L.i)*(t-L.k)*(L.n-t)) := by
  rw [L.ok.edge_eval]
  change -(L.F.coeff 4*((t-L.α)*(t-L.i)*(t-L.k)*(t-L.n))) = _
  ring

theorem true_fee :
    L.E.coeff 0 ≤ L.F.coeff 4*((L.η-L.α)*(L.i-L.η)*(L.k-L.η)*(L.n-L.η)) := by
  have hh : L.E.coeff 0 ≤ L.E.eval L.η := by
    rw [eval_eq_sum_range' (show L.E.natDegree < 5 from Nat.lt_succ_of_le L.e_deg)]
    have hm := L.ok.zpos true false 0
    have h := Finset.single_le_sum (s := Finset.range 5)
      (f := fun k => L.E.coeff k * L.η^k)
      (fun k _ => mul_nonneg (L.ok.widths false k) (pow_nonneg hm.le k))
      (show 0 ∈ Finset.range 5 by decide)
    simpa only [pow_zero,mul_one] using h
  have hn : L.F₁.eval L.η < 0 :=
    L.ok.second false true L.layout.re (L.layout.eb.trans (L.layout.bw.trans L.layout.wf))
  have he : L.E.eval L.η = L.F₁.eval L.η-L.F.eval L.η := eval_sub _ _ _
  rw [show L.F.coeff 4*((L.η-L.α)*(L.i-L.η)*(L.k-L.η)*(L.n-L.η)) =
    -L.F.eval L.η by rw [L.true_lower]; ring]
  linarith

def roots : (L.box A).Roots := by
  refine ⟨L.α,L.η,L.i,L.k,L.n,L.P.coeff 4 * L.F.coeff 4/L.Q.coeff 9,
    div_pos (mul_pos (L.ok.lead _) (L.ok.top _ _)) L.top,L.layout.pos,
    L.layout.first.trans (L.τa.trans (L.layout.ar.trans L.layout.re)),
    L.layout.eb.trans L.layout.bi,L.layout.ix,L.layout.xk,L.layout.kz,
    L.lp.trans L.pn,?_,?_⟩
  · have he : L.Q.eval L.j = L.P.eval L.j * L.F.eval L.j := by
      have hj : L.Y.eval L.j = 0 := L.ok.weak true 6 (by decide) (by decide) (by decide)
      rw [Q,Data.Q,eval_add,eval_mul,eval_mul,eval_mul,hj,mul_zero,zero_mul,add_zero]
    apply mul_left_cancel₀ L.top.ne'
    change L.Q.coeff 9*(L.box A).S L.j = _
    rw [← L.Q0,he,L.even_raw A,neg_mul,← mul_neg,L.true_lower]
    have := L.top
    field_simp
    rw [show (L.box A).j = L.j from rfl]
    ring
  · change L.P.coeff 4*L.E.coeff 0/L.Q.coeff 9 ≤ _
    have := L.top
    field_simp
    linarith only [mul_le_mul_of_nonneg_left L.true_fee (L.ok.lead false).le]

end Frame
end
end SPR.N9.Coda
