import SPR.N9.Quartet.RealWidth

/-!
# Contact of divided functions, including higher order zeros
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)


open Filter Topology

theorem density_pos {t : ℝ} (hv : L.v < t) (hl : t < L.l) : 0 < L.density t :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr (L.rv.trans hv)) (sub_pos.mpr (L.sv.trans hv)))
    (pow_pos (L.vpos.trans hv) 3)) (sub_pos.mpr hl)

theorem strip {t : ℝ} (ht : 0 < t) (o : Bool) :
    (L.D.Q true o).eval t = (L.D.Q false o).eval t - L.density t * L.f t := by
  rw [L.row,L.row,density,f,E,Data.W,eval_sub,X₀]
  field_simp
  ring

theorem equal {o : Bool} {g : ℝ → ℝ} {t a d : ℝ}
    (hv : L.v < t) (hl : t < L.l) (hz : (L.D.Q true o).eval t = 0)
    (he : ∀ z, L.v < z → z < L.l → L.density z * g z = (L.D.Q false o).eval z)
    (hf : HasDerivAt g a t) (hg : HasDerivAt L.f d t) :
    g t = L.f t ∧ a = d := by
  have h₀ : g t = L.f t := by
    apply mul_left_cancel₀ (L.density_pos hv hl).ne'
    rw [he _ hv hl]
    rw [L.strip (L.vpos.trans hv)] at hz
    exact sub_eq_zero.mp hz
  have hmin : IsLocalMin (fun z => g z - L.f z) t := by
    filter_upwards [lt_mem_nhds hv,gt_mem_nhds hl] with z hv' hl'
    simp only [h₀,sub_self,sub_nonneg]
    apply le_of_mul_le_mul_left _ (L.density_pos hv' hl')
    have h := (L.ok.sheet true o).nonneg _ (L.vpos.trans hv').le
    rw [L.strip (L.vpos.trans hv')] at h
    rw [he _ hv' hl']
    exact sub_nonneg.mp h
  exact ⟨h₀,sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hf.sub hg))⟩

/-- A one-sided comparison bounds the incoming derivative. Only an interior
minimum forces equality, otherwise the opposite corner is marked. -/
theorem equal_gain [L.Active] {g : ℝ → ℝ} {a d : ℝ}
    (he : ∀ z, L.v < z → z < L.l → L.density z * g z = L.S.eval z)
    (hf : HasDerivAt g a L.m) (hg : HasDerivAt L.f d L.m) :
    g L.m = L.gain * L.f L.m ∧ a ≤ L.gain * d ∧
      (a = L.gain * d ∨ (L.j < L.m ∧ (L.D.Q true true).eval L.m = 0)) := by
  have factor (z : ℝ) (hv : L.v < z) (hl : z < L.l) :
      tilted L.D L.gain z = L.density z * (g z - L.gain * L.f z) := by
    rw [tilted,L.strip (L.vpos.trans hv),mul_sub (L.density z),he z hv hl]
    unfold S
    ring
  have h₀ := L.hit
  have hl := L.mp.trans L.pl
  rw [factor L.m L.vm hl] at h₀
  have h := (mul_eq_zero.mp h₀).resolve_left (L.density_pos L.vm hl).ne'
  refine ⟨sub_eq_zero.mp h,?_⟩
  rcases L.source with hnear|⟨hj,hz,hnear⟩
  · have hmin : IsLocalMin (fun z => g z - L.gain * L.f z) L.m := by
      filter_upwards [hnear,lt_mem_nhds L.vm,gt_mem_nhds hl] with z hz hv hz'
      rw [factor z hv hz'] at hz
      rw [h]
      exact nonneg_of_mul_nonneg_right hz (L.density_pos hv hz')
    have e := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hf.sub (hg.const_mul L.gain)))
    exact ⟨e.le,Or.inl e⟩
  refine ⟨sub_nonpos.mp ?_,Or.inr ⟨hj,hz⟩⟩
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp
    (hf.sub (hg.const_mul L.gain))).1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds L.vm),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl),self_mem_nhdsWithin] with z hn hv hz' ht
  have hk := hn ht
  rw [factor z hv hz'] at hk
  simp only [slope_def_field,Pi.sub_apply,h,sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos
    (nonneg_of_mul_nonneg_right hk (L.density_pos hv hz')) (sub_nonpos.mpr (le_of_lt ht))

end Frame

end
end SPR.N9.Quartet
