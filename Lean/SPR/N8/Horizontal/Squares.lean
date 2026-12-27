import SPR.N8.Horizontal.Layout
import SPR.N8.Twin.Coefficients

/-!
# Four double roots and a cubic width

The four contact rows give the complete factorization of one sheet.
The degree bound on the odd width controls the subleading coefficient
of its neighbour.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Twin

variable {Q S : ℝ[X]} {a b w y : ℝ}

/-- Extract all four squares with the physical leading coefficient. -/
theorem squares (h : Early.Ray Q) (hd : Q.natDegree ≤ 8) (ha : 0 < a)
    (hab : a < b) (hbw : b < w) (hwy : w < y)
    (za : Q.eval a = 0) (zb : Q.eval b = 0) (zw : Q.eval w = 0) (zy : Q.eval y = 0) :
    (∀ t, Q.eval t = Q.coeff 8 * (a - t) ^ 2 * (b - t) ^ 2 * (w - t) ^ 2 * (y - t) ^ 2) ∧
    Q.coeff 7 = -2 * Q.coeff 8 * (a + b + w + y) := by
  have hb := ha.trans hab
  have hw := hb.trans hbw
  have haw := hab.trans hbw
  have hby := hbw.trans hwy
  obtain ⟨A,hA,dA,eA,cA⟩ := h.remove ha za
  obtain ⟨B,hB,dB,eB,cB⟩ := hA.remove hb (cA b hab zb)
  obtain ⟨U,hU,dU,eU,cU⟩ := hB.remove hw (cB w hbw (cA w haw zw))
  obtain ⟨V,_,dV,eV,_⟩ := hU.remove (hw.trans hwy)
    (cU y hwy (cB y hby (cA y (hab.trans hby) zy)))
  have he (t : ℝ) : V.eval t = V.eval 0 := by
    rw [eval_eq_sum_range' (show V.natDegree < 1 by omega),← coeff_zero_eq_eval_zero]
    simp
  let L := ((X-C a)^2*(X-C b)^2)*((X-C w)^2*(X-C y)^2)
  have hh : Q = C (V.eval 0)*L := by
    apply Polynomial.funext
    intro t
    rw [eA,eB,eU,eV,he]
    simp only [L,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    ring
  have ht := (((Top.double a).mul (Top.double b)).mul
    ((Top.double w).mul (Top.double y))).scale (V.eval 0)
  have hf : Q.coeff 8 = V.eval 0 := by rw [hh]; simpa using ht.lead
  constructor
  · intro t
    rw [hf,eA,eB,eU,eV,he]
    ring
  · rw [hf,hh]
    linarith only [ht.next]

theorem debit {D : ℝ[X]} {c d j m : ℝ} (hd : D.natDegree ≤ 3) (hp : 0 < m)
    (hw : 0 ≤ D.coeff 3)
    (he : ∀ t, S.eval t = Q.eval t + t * (m * ((c - t) * (d - t) * (j - t))) * D.eval t) :
    S.coeff 7 ≤ Q.coeff 7 := by
  let Z := (X-C (0:ℝ))*(X-C c)*((X-C d)*(X-C j))
  have hh := ((Top.linear 0).mul (Top.linear c)).mul ((Top.linear d).mul (Top.linear j))
  have hz : Top D 2 (D.coeff 3) (D.coeff 2) := ⟨hd,rfl,rfl⟩
  have ht : (Z*D).coeff 7 = D.coeff 3 := by simpa [Z] using (hh.mul hz).lead
  have hs : S = Q-C m*(Z*D) := by
    apply Polynomial.funext
    intro t
    simp only [he,Z,eval_sub,eval_mul,eval_X,eval_C]
    ring
  rw [hs,coeff_sub,coeff_C_mul,ht]
  exact sub_le_self _ (mul_nonneg hp.le hw)

end
end SPR.N8.Horizontal
