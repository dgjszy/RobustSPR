import SPR.N8.Inversion.Box
import SPR.N8.Origin.Synthesis
import SPR.N8.Translation.StrictTest

/-!
# Strictification of a proper weak numerator when the constant is fixed

Reversal converts a vanishing eighth coefficient into a vanishing
constant. The direct origin exclusion gives a strict numerator on the
reciprocal box. The positive leading and constant coefficients of that
strict numerator guarantee strictness at zero and exact degree on return.
-/

namespace SPR.N8

open Polynomial SPR.General

noncomputable section

variable {K : Box 8}

namespace Inversion

variable {r : ℝ} (hr : 0 < r) (hl : K.lower 0 = r⁻¹) (hu : K.upper 0 = r⁻¹)

include hl hu

/-- A strict numerator on the reciprocal box returns to one on the original box. -/
theorem pull (hs : K.Stable) (h : (mate K hr).HasSPR) : K.HasSPR := by
  obtain ⟨b,hd,hb⟩ := h
  have ha := member hr hl hu (K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl,K.ordered j⟩))
  obtain ⟨hh,hp⟩ := Shift.strict_test_hurwitz ha.1 ha.2.1
    (mate_stable hr hl hu hs _ ha) hd (hb _ ha)
  have hc := Hurwitz.hurwitz_coeff_pos hh hp 0 (Nat.zero_le _)
  refine ⟨flip r⁻¹ b,degree_eq (inv_ne_zero hr.ne') hd.le hc.ne',?_⟩
  intro a hA w
  by_cases hw : w = 0
  · have htop : 0 < b.coeff 8 := by rw [← hd]; exact hp
    have h0 := Hurwitz.hurwitz_coeff_pos (hs _ hA)
      (by rw [hA.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
    rw [hw,at_zero,coeff _ _ (Nat.zero_le 8)]
    exact div_pos (mul_pos (inv_pos.mpr hr) htop) h0
  · rw [← ratio hr.ne' hA.2.1.le (degree_le _ hd.le) hw]
    have he := flip_invol (inv_ne_zero hr.ne') b
    rw [inv_inv] at he
    rw [he]
    exact hb _ (member hr hl hu hA) _

/-- A lower-degree weak solution reverses to one vanishing at zero. -/
theorem push_proper (hs : K.Stable) {f : ℝ[X]} (hn : f ≠ 0) (hd : f.natDegree < 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) : (mate K hr).HasSPR := by
  have hz : (flip r f).coeff 0 = 0 := by
    rw [coeff _ _ (Nat.zero_le 8),Nat.sub_zero,coeff_eq_zero_of_natDegree_lt hd,mul_zero]
  have hn' : flip r f ≠ 0 := by
    intro he
    have hi := flip_invol hr.ne' f
    rw [he] at hi
    exact hn (by simpa [flip] using hi.symm)
  apply hasSPR_of_weak_zero (mate_stable hr hl hu hs) hn' (degree_le r hd.le) hz
  intro a ha w
  by_cases h : w = 0
  · rw [h,at_zero,hz,zero_div]
  · rw [← ratio (inv_ne_zero hr.ne') ha.2.1.le (degree_le _ hd.le) h,flip_invol hr.ne']
    exact hw _ (inverse_member hr hl hu ha) _

end Inversion

/-- Same-box synthesis for any nonzero weak numerator of degree below eight
when the denominator constant is common to the entire box. -/
theorem hasSPR_of_fixed_constant_proper (hs : K.Stable) (he : K.lower 0 = K.upper 0)
    {f : ℝ[X]} (hn : f ≠ 0) (hd : f.natDegree < 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) : K.HasSPR := by
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  have hc := Hurwitz.hurwitz_coeff_pos (hs _ ha)
    (by rw [ha.1.leadingCoeff]; norm_num) (0 : Fin 8).val (Nat.zero_le _)
  rw [coeff_monicPoly] at hc
  have hr := inv_pos.mpr hc
  have hl := (inv_inv (K.lower 0)).symm
  have hu := he.symm.trans hl
  exact Inversion.pull hr hl hu hs (Inversion.push_proper hr hl hu hs hn hd hw)

/-- A selected infinity on a failed box forces positive width at the constant. -/
theorem Witness.constant_active (W : Witness K) (h : W.chart = .infinity) :
    K.lower 0 < K.upper 0 := by
  have hz := W.actual.right
  rw [h] at hz
  have ht : (numeratorPoly W.cert.weak).coeff 8 = 0 := by
    by_contra hn
    rw [if_neg hn] at hz
    contradiction
  obtain ⟨hn,hd,hp,hw,_⟩ := weakReference_properties W.stable W.cert
  refine (K.ordered 0).lt_of_ne fun he ↦ W.failed
    (hasSPR_of_fixed_constant_proper W.stable he hn ?_ hw)
  rcases hd with hd | hd
  · omega
  · have he := (congrArg (numeratorPoly W.cert.weak).coeff hd).trans ht
    exact (hp.ne' he).elim

end
end SPR.N8
