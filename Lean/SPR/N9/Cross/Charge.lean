import SPR.N9.Cross.Upper

/-!
# Keeping the one negative pole and the variable central point on the same chord
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open Relay

abbrev gain (t : ℝ) := step L.u L.v t

theorem saturated {g : ℝ} (h : L.Pole g) :
    2 * (L.gain L.a + L.gain L.b + L.gain L.m + L.gain L.p) + L.gain (-g) =
      growth L.u L.v L.P + growth L.u L.v L.E := by
  rw [←L.K_growth,h.identity]
  let q := quad L.a L.b L.m L.p
  let e := C (L.K.coeff 9) * (X + C g)
  have qne (t : ℝ) (h₁ : L.b < t) (h₂ : t < L.m) : (q ^ 2).eval t ≠ 0 := by
    simp only [eval_pow,q,quad,eval_mul,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (L.ab.trans h₁).ne') (sub_ne_zero.mpr h₁.ne'))
      (sub_ne_zero.mpr h₂.ne)) (sub_ne_zero.mpr (h₂.trans L.mp).ne))
  have ep (t : ℝ) (ht : 0 < t) : 0 < e.eval t := by
    simp only [e,eval_mul,eval_C,eval_add,eval_X]
    exact mul_pos h.lead (add_pos ht h.pos)
  have hu := qne L.u L.bu (L.uv.trans L.vm)
  have hv := qne L.v (L.bu.trans L.uv) L.vm
  have grow : growth L.u L.v e = L.gain (-g) := by
    simp only [e,gain,growth,eval_mul,eval_C,eval_add,eval_X,Ratio.step,changeLog,sub_neg_eq_add]
    rw [Real.log_mul h.lead.ne' (add_pos L.upos h.pos).ne',
      Real.log_mul h.lead.ne' (add_pos L.vpos h.pos).ne']
    ring
  rw [growth_mul hu hv (ep _ L.upos).ne' (ep _ L.vpos).ne',growth_sq]
  have eq : growth L.u L.v q = L.gain L.a + L.gain L.b + L.gain L.m + L.gain L.p := by
    apply four_growth L.ab (L.bu.trans (L.uv.trans L.vm)) L.mp
      (Quintic.Terms.four _ _ _ _).degree
    · simp
    · simp
    · simp
    · simp
    · rw [eval_pow] at hu; exact fun he ↦ hu (by unfold q quad; rw [he]; norm_num)
    · rw [eval_pow] at hv; exact fun he ↦ hv (by unfold q quad; rw [he]; norm_num)
  rw [eq,grow]

theorem budget {g o : ℝ} (hg : L.Pole g) (ho : L.v < o) (hk : o < L.k) :
    L.gain L.p + L.gain (-g) < L.gain L.d + L.gain L.z - L.gain o := by
  have h := L.first_bound
  have h₀ := L.early.balance L.early₂ L.ok false true (by decide) (by decide)
  rw [L.early.edge_growth L.early₂ L.ok false false (by decide),
    L.early.edge_growth L.early₂ L.ok true true (by decide),
    L.early.weak_growth L.early₂ L.ok true] at h₀
  change growth L.u L.v L.P + (L.gain L.f + L.gain L.i + L.gain L.k + L.gain L.n) =
    L.gain 0 + (L.gain L.c + L.gain L.d + L.gain L.j + L.gain L.z)+
      (L.gain L.ξ + L.gain L.β + L.gain L.N + L.gain L.O) at h₀
  have hw : growth L.u L.v L.F₁ = L.gain L.ρ + L.gain L.π + L.gain L.γ + L.gain L.δ := by
    rw [factor_growth (L.ok.z_order false true).injective (L.ok.edge false true)
      (L.ok.root false true) L.F₁_pos.ne' ((L.ok.pos false _ L.vpos).trans L.second).ne',
      Fin.sum_univ_four]
  unfold gain at h₀ hw ⊢
  have hs := L.saturated hg
  unfold gain at hs
  linarith only [h,h₀,hs,hw,step_left L.uv L.fpos L.fu,step_left L.uv L.ρc L.cu,
    step_left L.uv L.ca L.au,step_left L.uv L.ξπ L.πu,step_left L.uv L.πb L.bu,
    step_middle L.ui L.iβ L.βv,step_right L.uv ho hk,step_right L.uv L.vj L.jm,
    step_right L.uv L.vγ L.γj,step_right L.uv L.vδ L.δn,
    step_right L.uv L.vN (L.Nδ.trans L.δp),step_neg L.uv L.vO]


end Frame

end
end SPR.N9.Cross

