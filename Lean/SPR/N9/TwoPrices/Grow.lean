import SPR.N9.TwoPrices.Factors

/-!
# Use the correct relative positions of the weak poles
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

theorem rv : C.r < C.v := C.ra.trans (av C)
theorem sv : C.s < C.v := C.su.trans C.uv
theorem πv : C.π < C.v := C.πb.trans (bv C)
theorem ρv : C.ρ < C.v := C.ρη.trans C.ηv
theorem ρa : C.ρ < C.a := C.ρc.trans C.ca

theorem early {t : ℝ} (ht : C.v < t) (hs : small C t) :
    (grow C C.a t)^2 * grow C C.b t ≤
      grow C C.r t * grow C C.ρ t * grow C C.π t * (1+5*((t-C.v)*budget C)) := by
  have hr := growing C (rv C) ht
  have hρ := growing C (ρv C) ht
  have hπ := growing C (πv C) ht
  have ha := growing C (av C) ht
  have hb := growing C (bv C) ht
  have h₁ : grow C C.a t ≤ grow C C.ρ t * (1+(t-C.v)*eA C) := by
    apply (ratio C (ρa C) (av C) ht).trans
    apply mul_le_mul_of_nonneg_left _ hρ.le
    have hh : Z C < left C.ρ C.v := one_div_lt_one_div_of_lt
      (sub_pos.mpr (ρv C)) (sub_lt_self _ (C.origin.trans (C.ωα.trans C.αρ)))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hh.le _)
      (sub_pos.mpr ht).le)
  have h₂ : grow C C.a t ≤ grow C C.r t * (1+(t-C.v)*eR C) :=
    ratio C C.ra (av C) ht
  have h₃ : grow C C.b t ≤ grow C C.π t * (1+(t-C.v)*eB C) :=
    ratio C C.πb (bv C) ht
  rw [sq]
  have h₄ := mul_le_mul h₁ h₂ ha.le (ha.trans_le h₁).le
  refine (mul_le_mul h₄ h₃ hb.le ((mul_pos ha ha).trans_le h₄).le).trans ?_
  convert mul_le_mul_of_nonneg_left (pack C ht hs) (mul_pos (mul_pos hr hρ) hπ).le using 1
  ring

def low := min (2*B C) (radius C-budget C)

theorem extra : low C + 2*(B₀ C-B C) < left C.s C.v := by
  have h := last C
  change left C.s C.v = 2*A₀ C-left C.r C.v+2*B₀ C+
    H₀ C-2*P₀ C+right C.l C.v-2*Q₀ C-W C at h
  apply (add_le_add (min_le_right _ _) le_rfl).trans_lt
  unfold budget
  linarith only [h,Ar C,Za C,Hh C,pP C,qQ C,pos_l C]

theorem head {t : ℝ} (ht : C.v < t) :
    grow C C.b t * (1+(t-C.v)*low C) < grow C C.s t * grow C C.π t := by
  have h := mul_lt_mul_of_pos_left (extra C) (sub_pos.mpr ht)
  have hg := mul_lt_mul_of_pos_right h (growing C (πv C) ht)
  have hp := mul_le_mul_of_nonneg_left (show low C ≤ 2*B C from min_le_left _ _)
    (mul_pos (sq_pos_of_pos (sub_pos.mpr ht)) (pos_b C)).le
  have hb := mul_pos (sub_pos.mpr ht) (sub_pos.mpr (Bb C))
  unfold B₀ B at hb
  unfold eB B₀ B at hp
  unfold B₀ B at hg
  unfold grow at *
  linarith only [hg,hp,hb]

end Band

end
end SPR.N9.TwoPrices
