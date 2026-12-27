import SPR.N9.Quartet.Transition

/-!
# The left rate and its two possible sources
-/
namespace SPR.N9.Quartet
noncomputable section

open Polynomial Bands Ratio Normal Filter Topology
open SPR.N8.Fourth (Rate)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)

def input := I.spectralRate - divRate L

theorem input_rate {g : ℝ → ℝ} {a : ℝ}
    (he : ∀ z, L.v < z → z < L.l → L.density z * g z = L.S.eval z)
    (hf : HasDerivAt g a L.m) :
    g L.m = L.gain * L.f L.m ∧ a = L.gain * L.f L.m * I.input := by
  have hl := L.mp.trans L.pl
  have hd : Rate L.m L.density (divRate L) :=
    (((rise (L.rv.trans L.vm)).mul (rise (L.sv.trans L.vm))).mul (third (unit L.mpos))).mul
      (down hl)
  have hh := divide I.sheet_rate hd (L.density_pos L.vm hl)
  have h₀ := (L.equal_gain he hf L.left_rate).1
  have hq : (fun t => L.S.eval t / L.density t) =ᶠ[𝓝 L.m] g := by
    filter_upwards [lt_mem_nhds L.vm,gt_mem_nhds hl] with z hv hz
    exact (div_eq_iff (L.density_pos hv hz).ne').mpr ((he z hv hz).symm.trans (mul_comm _ _))
  unfold Rate at hh
  refine ⟨h₀,?_⟩
  rw [←h₀,← hq.eq_of_nhds]
  exact (hf.congr_of_eventuallyEq hq).unique hh

/-- A true second corner contributes a term whose value and rate come
from the same odd width. -/
theorem source :
    L.gain * L.f L.m * I.input = L.gain * (L.f L.m * L.rate L.m) ∨
    (L.j < L.m ∧ L.gain * L.f L.m * I.input = L.f L.m * L.rate L.m +
      (L.gain * L.f L.m - L.f L.m) * L.boost) := by
  have hd : Rate L.m L.density (divRate L) :=
    (((rise (L.rv.trans L.vm)).mul (rise (L.sv.trans L.vm))).mul (third (unit L.mpos))).mul
      (down (L.mp.trans L.pl))
  have hh := divide I.sheet_rate hd (L.density_pos L.vm (L.mp.trans L.pl))
  have he (t : ℝ) (hv : L.v < t) (hl : t < L.l) :
      L.density t * (L.S.eval t / L.density t) = L.S.eval t :=
    mul_div_cancel₀ _ (L.density_pos hv hl).ne'
  unfold Rate at hh
  obtain ⟨hv,hr⟩ := I.input_rate he hh
  rw [← hr]
  rcases (L.equal_gain he hh (L.f_rate L.hm)).2.2 with h|⟨hj,hz⟩
  · exact Or.inl h
  refine Or.inr ⟨hj,?_⟩
  rw [←hv]
  exact L.difference_rate he hh hj hz

theorem transfer {c d t : ℝ} (ht : 0 ≤ t)
    (hf : t ≤ L.f L.m * (c * L.rate L.m - d))
    (hb : L.j < L.m → 0 ≤ c * L.boost - d) :
    t ≤ L.gain * L.f L.m * (c * I.input - d) := by
  rcases I.source with h|⟨hj,h⟩
  · have he := hf.trans (le_mul_of_one_le_left (ht.trans hf) L.high)
    linarith only [he,congrArg (fun z => c * z) h]
  have hp := sub_nonneg.mpr (le_mul_of_one_le_left (L.f_pos L.hm).le L.high)
  linarith only [hf,mul_nonneg hp (hb hj),congrArg (fun z => c * z) h]

end Plot

end
end SPR.N9.Quartet
