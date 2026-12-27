import SPR.N8.Translation.Stable

/-!
# First loss with only the upper even endpoint moving

The fixed compact parameter space is the product of the ordinary unit
cube with compactified squared frequency. Each layer maps onto precisely
the independent box, also at singleton coordinates. Thus the general
first-loss lemma applies with the lower even and both odd ends fixed.
-/

namespace SPR.N8.Shift

open Polynomial Set SPR.General

noncomputable section

/-- Unit parameters for eight independent coefficients and one compact frequency. -/
def domain : Set ((Fin 8 → ℝ) × ℝ) := Icc 0 1 ×ˢ Icc 0 1

variable (K : Box 8) (c : ℝ)

/-- Point in the translated box in terms of independent unit parameters. -/
def interpolate (r : ℝ) (v : Fin 8 → ℝ) (j : Fin 8) : ℝ :=
  endpoint K c r false j + v j * (endpoint K c r true j - endpoint K c r false j)

/-- Continuous extension of the family to all real scale parameters. -/
def rows (p : ℝ × ((Fin 8 → ℝ) × ℝ)) : RowSpace 8 :=
  compactRow (monicPoly (interpolate K c p.1 p.2.1)) p.2.2

theorem continuous_endpoint (u : Bool) (j : Fin 8) :
    Continuous (fun r ↦ endpoint K c r u j) := by
  have h (v : Bool) : Continuous (fun r ↦ axisCoeff K c r j v) := by
    unfold axisCoeff
    split
    · cases v
      · simp only [even_lower]
        exact continuous_const
      · simp only [even_upper, coeff_add, coeff_C_mul]
        fun_prop
    · exact continuous_const
  unfold endpoint
  split
  · exact h _
  · exact (h _).neg

theorem continuous_rows : Continuous (rows K c) := by
  let f (p : ℝ × ((Fin 8 → ℝ) × ℝ)) := (interpolate K c p.1 p.2.1,p.2.2)
  have h₁ : Continuous (fun p : ℝ × ((Fin 8 → ℝ) × ℝ) ↦ interpolate K c p.1 p.2.1) := by
    apply continuous_pi
    intro j
    have hj : Continuous (fun p : ℝ × ((Fin 8 → ℝ) × ℝ) ↦ p.2.1 j) :=
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have he (u : Bool) : Continuous (fun p : ℝ × ((Fin 8 → ℝ) × ℝ) ↦
        endpoint K c p.1 u j) := (continuous_endpoint K c u j).comp continuous_fst
    exact (he false).add (hj.mul ((he true).sub (he false)))
  have hf : Continuous f := h₁.prodMk (continuous_snd.comp continuous_snd)
  change Continuous ((fun x : (Fin 8 → ℝ) × ℝ ↦
    compactRow (n := 8) (monicPoly x.1) x.2) ∘ f)
  exact (continuous_compactRow 8).comp hf

private theorem interpolate_scalar {a l u : ℝ} (h : l ≤ a ∧ a ≤ u) :
    ∃ x ∈ Icc (0 : ℝ) 1, l + x * (u-l) = a := by
  rcases (h.1.trans h.2).eq_or_lt with he | hl
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  · have hp := sub_pos.mpr hl
    refine ⟨(a-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr h.1) hp.le, ?_⟩, ?_⟩
    · exact (div_le_one hp).mpr (by linarith only [h.2])
    · rw [div_mul_cancel₀ _ hp.ne']
      ring

variable {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)

theorem rows_image :
    (fun x ↦ rows K c (r,x)) '' domain = (box K c r hc hr).compactRows := by
  let J := box K c r hc hr
  ext row
  constructor
  · rintro ⟨⟨v,s⟩,⟨hv,hs⟩,rfl⟩
    refine ⟨(interpolate K c r v,s), ⟨Box.mem_coefficients_iff.mpr ?_,hs⟩,rfl⟩
    intro j
    have hw := sub_nonneg.mpr (J.ordered j)
    change J.lower j ≤ J.lower j + v j * (J.upper j - J.lower j) ∧
      J.lower j + v j * (J.upper j - J.lower j) ≤ J.upper j
    refine ⟨le_add_of_nonneg_right (mul_nonneg (hv.1 j) hw), ?_⟩
    have h := mul_le_mul_of_nonneg_right (show v j ≤ 1 from hv.2 j) hw
    linarith
  · rintro ⟨⟨a,s⟩,⟨ha,hs⟩,rfl⟩
    choose v hv he using fun j ↦ interpolate_scalar (Box.mem_coefficients_iff.mp ha j)
    have hve : interpolate K c r v = a := funext he
    refine ⟨(v,s), ⟨⟨fun j ↦ (hv j).1, fun j ↦ (hv j).2⟩,hs⟩, ?_⟩
    unfold rows
    dsimp only
    rw [hve]

theorem strictAt_iff :
    strictAt (rows K c) domain r ↔ (box K c r hc hr).StrictRows := by
  rw [Box.StrictRows, ← rows_image K hc hr]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b, fun x ⟨y,hy,he⟩ ↦ he ▸ hb y hy⟩
  · rintro ⟨b,hb⟩
    exact ⟨b, fun y hy ↦ hb _ ⟨y,hy,rfl⟩⟩

/-- Every failed translated family yields a new actual contact certificate
at a strictly positive retained fraction of the even width. -/
theorem first_loss (hs : K.Stable) (hf : ¬ K.HasSPR) (hl : c < firstEven hs)
    (hf₁ : ¬ (box K c 1 hc zero_le_one).HasSPR) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ ¬ (box K c r hc hr.le).HasSPR ∧
      Nonempty (box K c r hc hr.le).ContactCertificate := by
  have hD : IsCompact domain := isCompact_Icc.prod isCompact_Icc
  have hd : domain.Nonempty := ⟨(0,0), ⟨le_rfl,by exact fun _ ↦ zero_le_one⟩,
    ⟨le_rfl,zero_le_one⟩⟩
  have h₀ : strictAt (rows K c) domain 0 := (strictAt_iff K hc le_rfl).mpr
    ((box K c 0 hc le_rfl).strictRows_of_hasSPR
      (stable hc le_rfl hs hf hl zero_le_one) (hasSPR_zero hc hs hf hl))
  have h₁ : ¬ strictAt (rows K c) domain 1 := by
    intro hh
    have H := (strictAt_iff K hc zero_le_one).mp hh
    obtain ⟨b,hb,_,_,hpos⟩ := (box K c 1 hc zero_le_one).exists_numerator_of_strictRows
      (stable hc zero_le_one hs hf hl le_rfl) H
    exact hf₁ ⟨b,hb,hpos⟩
  obtain ⟨s, h, hfail, ⟨b,hb,hw⟩, _⟩ :=
    SPR.General.exists_first_loss (continuous_rows K c) hD hd h₀ h₁
  let J := box K c s hc h.1.le
  have hJ : J.Stable := stable hc h.1.le hs hf hl h.2
  have hF : ¬ J.HasSPR := fun hh ↦
    hfail ((strictAt_iff K hc h.1.le).mpr (J.strictRows_of_hasSPR hJ hh))
  refine ⟨s, h.1, h.2, hF, Box.exists_contactCertificate hJ hF b hb ?_⟩
  rw [← rows_image]
  rintro row ⟨y,hy,rfl⟩
  exact hw y hy

end
end SPR.N8.Shift
