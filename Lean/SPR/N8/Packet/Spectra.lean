import SPR.N8.Recovery.Retention
import SPR.N8.Third.Strip

/-!
# Leading coefficients and endpoint factors of the four boundary spectra

For the long paths the actual positive eighth coefficient survives.
All four spectra retain this same coefficient. A selected lower
origin produces a second zero factor in the undivided pairing.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound Third

noncomputable section

variable {K : Box 8} (u : Run K)

theorem top_P : u.P.coeff 4 = u.top := by
  norm_num [P,coeff_evenAxis,top]

theorem S_degree (e v : Bool) : (u.S e v).natDegree ≤ 8 ∧ (u.S e v).coeff 8 = u.top := by
  have h₁ : u.P.natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
  have h₂ : (u.E e).natDegree ≤ 4 := even_degree _ _ _ _
  have h₃ : u.Q.natDegree ≤ 3 := oddAxis_degree_le (natDegree_numeratorPoly_le _)
  have h₄ : (u.H v).natDegree ≤ 3 := odd_degree _ _ _
  have hd : (X * u.Q * u.H v).natDegree ≤ 7 := by
    apply natDegree_mul_le.trans
    have ht := natDegree_mul_le.trans (add_le_add (natDegree_X (R := ℝ)).le h₃)
    exact add_le_add ht h₄
  rw [S]
  refine ⟨natDegree_add_le_of_degree_le (natDegree_mul_le.trans (add_le_add h₁ h₂))
    (hd.trans (by decide)),?_⟩
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 7 < 8)),
    add_zero,show 8 = 4+4 by rfl,coeff_mul_add_eq_of_natDegree_le h₁ h₂,u.top_P,
    show (u.E e).coeff 4 = 1 from even_top _ _ _ _,mul_one]

theorem sheet (hp : 0 < u.top) (e v : Bool) : Sheet (u.S e v) 8 :=
  ⟨(u.S_degree e v).1,(u.S_degree e v).2.trans_gt hp,fun _ ht ↦ u.S_nonneg _ _ ht.le⟩

theorem lower_factorization (v : Bool) : u.S false v = X * u.lowerSpectrum v := by
  change u.P * u.A + X * u.Q * u.H v = _
  rw [u.factor,lowerSpectrum]
  ring

theorem lower_sheet (hp : 0 < u.top) (v : Bool) : Sheet (u.lowerSpectrum v) 7 := by
  have h := u.sheet hp false v
  rw [u.lower_factorization] at h
  refine ⟨?_,?_,fun _ ht ↦ u.lower_nonneg _ ht.le⟩
  · have hd := h.degree
    by_cases hz : u.lowerSpectrum v = 0
    · simp [hz]
    rw [natDegree_mul X_ne_zero hz,natDegree_X] at hd
    omega
  · have ht := h.top
    rw [show 8 = 7+1 by rfl,coeff_X_mul] at ht
    exact ht

namespace Grid

variable {u} (g : u.Grid)

theorem selected_zero {e v : Bool} {j : Fin 9} (he : u.sideE j = e) (hv : u.sideH j = v) :
    (u.S e v).eval (g.x j) = 0 := by
  rw [← he,← hv]
  exact u.limit_zero (g.limit j)

theorem double_origin (hp : 0 < u.top) (hx : g.x 0 = 0) (hv : u.sideH 0 = false) :
    ∃ L : ℝ[X], Sheet L 6 ∧ ∀ t, (u.S false false).eval t = t^2 * L.eval t := by
  have hz := g.lower_eq (g.lower_at_zero hx)
  rw [hv,hx] at hz
  obtain ⟨L,he⟩ := dvd_iff_isRoot.mpr hz
  rw [C_0,sub_zero] at he
  have h := u.lower_sheet hp false
  rw [he] at h
  refine ⟨L,⟨?_,?_,?_⟩,?_⟩
  · have hd := h.degree
    by_cases hl : L = 0
    · simp [hl]
    rw [natDegree_mul X_ne_zero hl,natDegree_X] at hd
    omega
  · have ht := h.top
    rw [show 7 = 6+1 by rfl,coeff_X_mul] at ht
    exact ht
  · intro x ht
    have hn := h.nonneg _ ht
    rw [eval_mul,eval_X] at hn
    exact nonneg_of_mul_nonneg_right hn ht
  · intro t
    rw [u.lower_factorization,he,eval_mul,eval_mul,eval_X]
    ring

end Grid
end
end SPR.N8.Shift.Run
