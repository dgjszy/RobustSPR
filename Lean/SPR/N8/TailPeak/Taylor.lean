import Mathlib.Tactic

/-!
# A second order expansion along a scaled affine line

The remainder is a continuous function, so both extremum conditions
can be read without differentiating a quotient twice.
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Filter Topology

/-- The first two derivatives at zero with an explicit continuous remainder. -/
def Jet (f : ℝ → ℝ) (a b : ℝ) :=
  ∃ r : ℝ → ℝ, Continuous r ∧ ∀ x, f x = f 0 + x * a + x ^ 2 * (b / 2 + x * r x)

namespace Jet

variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem add (h : Jet f a b) (k : Jet g c d) : Jet (fun x => f x + g x) (a + c) (b + d) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := k
  exact ⟨fun x => r x+s x,hr.add hs,fun x => by dsimp only; rw [he x,hf x]; ring⟩

theorem sub (h : Jet f a b) (k : Jet g c d) : Jet (fun x => f x - g x) (a - c) (b - d) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := k
  exact ⟨fun x => r x-s x,hr.sub hs,fun x => by dsimp only; rw [he x,hf x]; ring⟩

theorem mul (h : Jet f a b) (k : Jet g c d) :
    Jet (fun x => f x * g x) (a * g 0 + f 0 * c) (b * g 0 + 2 * a * c + f 0 * d) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := k
  refine ⟨fun x => r x*g 0+f 0*s x+a*(d/2+x*s x)+c*(b/2+x*r x)+
    x*(b/2+x*r x)*(d/2+x*s x),by fun_prop,fun x => ?_⟩
  dsimp only; rw [he x,hf x]
  ring

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i, Jet (f i) (a i) (b i)) :
    Jet (fun x => ∑ i, f i x) (∑ i, a i) (∑ i, b i) := by
  classical
  unfold Jet at h
  choose r hr he using h
  refine ⟨fun x => ∑ i, r i x,continuous_finsetSum _ (fun i _ => hr i),fun x => ?_⟩
  simp only [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => he i x)

theorem maximum (h : Jet f a b) (hm : IsLocalMax f 0) : a = 0 ∧ b ≤ 0 := by
  obtain ⟨r,hr,he⟩ := h
  have test {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), p x) :
      ∃ x, 0 < x ∧ p x := by
    exact ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists.imp fun _ h => h.symm
  have hs : Continuous (fun x => a+x*(b/2+x*r x)) := by fun_prop
  have ha : a = 0 := by
    rcases lt_trichotomy a 0 with h|h|h
    · have hh : ∀ᶠ x in 𝓝 (0:ℝ), a+(-x)*(b/2+(-x)*r (-x)) < 0 :=
        (hs.comp continuous_neg).continuousAt.eventually (gt_mem_nhds (by simpa using h))
      have hn : ∀ᶠ x in 𝓝 (0:ℝ), f (-x) ≤ f 0 :=
        (continuous_neg.tendsto (0:ℝ)).eventually (by rw [neg_zero]; exact hm)
      obtain ⟨x,hx,hl,hu⟩ := test (hh.and hn)
      rw [he (-x)] at hu
      linarith only [hu,mul_neg_of_pos_of_neg hx hl]
    · exact h
    · have hh : ∀ᶠ x in 𝓝 (0:ℝ), 0 < a+x*(b/2+x*r x) :=
        hs.continuousAt.eventually (lt_mem_nhds (by simpa using h))
      obtain ⟨x,hx,hl,hu⟩ := test (hh.and hm)
      change f x ≤ f 0 at hu
      rw [he x] at hu
      linarith only [hu,mul_pos hx hl]
  refine ⟨ha,?_⟩
  by_contra! hb
  have ht : Continuous (fun x => b/2+x*r x) := by fun_prop
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), 0 < b/2+x*r x :=
    ht.continuousAt.eventually (lt_mem_nhds (by simpa using half_pos hb))
  obtain ⟨x,hx,hl,hu⟩ := test (hh.and hm)
  change f x ≤ f 0 at hu
  rw [he x,ha] at hu
  linarith only [hu,mul_pos (sq_pos_of_pos hx) hl]

end Jet

end
end SPR.N8.TailPeak
