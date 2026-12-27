import SPR.N8.Boundary.PositiveWidth
import Mathlib.Data.Nat.Nth

/-!
# Selection of an actual boundary sequence

A sequence of strict translations approaching the first root is taken
before choosing a repeated word. The layer witnesses need not agree
with the starting witness. We use compactness only for the retained
fraction and the normalized weak coefficient vector.
-/

namespace SPR.N8.Shift

open Polynomial Set Filter Metric SPR.General
open scoped Topology

noncomputable section

/-- A common cut pair and a unit weak limit along actual first-loss layers. -/
structure Run (K : Box 8) where
  base : Witness K
  positive : base.chart = .positive
  s : ℕ → Layer K
  chart : ∀ i, (s i).witness.chart = .positive
  cuts : ℕ × ℕ
  repeated : ∀ i, (s i).witness.cuts = cuts
  increasing : StrictMono (fun i ↦ (s i).c)
  inside : ∀ i, (s i).c ∈ Ioo (0 : ℝ) (firstEven base.stable)
  tend_c : Tendsto (fun i ↦ (s i).c) atTop (𝓝 (firstEven base.stable))
  θ : ℝ
  retained : θ ∈ Ioc (0 : ℝ) 1
  tend_r : Tendsto (fun i ↦ (s i).r) atTop (𝓝 θ)
  b : RowSpace 8
  unit : ‖b‖ = 1
  tend_b : Tendsto (fun i ↦ (s i).witness.cert.weak) atTop (𝓝 b)

variable {K : Box 8}

namespace Run

theorem survives (u : Run K) : u.cuts ∈ PhaseChart.positive.survivors := by
  have h := (u.s 0).witness.survives
  rwa [u.chart 0, u.repeated 0] at h

private theorem repeat_cuts (s : ℕ → Layer K)
    (h : ∀ i, (s i).witness.chart = .positive) :
    ∃ d : ℕ × ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, (s (φ n)).witness.cuts = d := by
  let I := PhaseChart.positive.survivors.toFinset
  have hfreq : ∃ᶠ n in atTop, ∃ d ∈ I, (s n).witness.cuts = d := by
    apply Frequently.of_forall
    intro n
    have hx := (s n).witness.survives
    rw [h n] at hx
    exact ⟨_, List.mem_toFinset.mpr hx, rfl⟩
  obtain ⟨d,_,hd⟩ := (frequently_exists_finset I).mp hfreq
  have hi := Nat.frequently_atTop_iff_infinite.mp hd
  exact ⟨d, _, Nat.nth_strictMono hi, Nat.nth_mem_of_infinite hi⟩

private theorem compact_selection (s : ℕ → Layer K) :
    ∃ (θ : ℝ) (b : RowSpace 8) (φ : ℕ → ℕ), StrictMono φ ∧ θ ≤ 1 ∧ ‖b‖ = 1 ∧
      Tendsto (fun i ↦ (s (φ i)).r) atTop (𝓝 θ) ∧
      Tendsto (fun i ↦ (s (φ i)).witness.cert.weak) atTop (𝓝 b) := by
  let S := Icc (0 : ℝ) 1 ×ˢ sphere (0 : RowSpace 8) 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  let x (i : ℕ) := ((s i).r,(s i).witness.cert.weak)
  have hx (i : ℕ) : x i ∈ S := by
    refine ⟨⟨(s i).hr.le,(s i).cap⟩, ?_⟩
    simpa [mem_sphere, dist_zero_right] using (s i).witness.cert.weak_norm
  obtain ⟨⟨θ,b⟩, ⟨hθ,hb⟩, φ, hφ, hl⟩ := hS.tendsto_subseq hx
  exact ⟨θ,b,φ,hφ,hθ.2,by simpa [mem_sphere, dist_zero_right] using hb,hl.fst_nhds,hl.snd_nhds⟩

/-- Either one of the translated boxes has a different chart, or a genuine
repeated positive word reaches the boundary with positive retained fraction. -/
theorem select (w : Witness K) (h : w.chart = .positive) :
    (∃ s : Layer K, (s.c ∈ Ioo (0 : ℝ) (firstEven w.stable)) ∧
      s.witness.chart ≠ .positive) ∨ ∃ u : Run K, u.base = w := by
  obtain ⟨c, hm, hc, ht⟩ := exists_seq_strictMono_tendsto' (firstEven_pos w.stable)
  choose s hs using fun i ↦ Layer.exists_at w h (hc i).1 (hc i).2
  by_cases hchart : ∀ i, (s i).witness.chart = .positive
  · right
    obtain ⟨d, φ, hφ, hd⟩ := repeat_cuts s hchart
    obtain ⟨θ, b, ψ, hψ, hθ, hb, hr, hlim⟩ := compact_selection (s ∘ φ)
    let a := φ ∘ ψ
    have ha : StrictMono a := hφ.comp hψ
    have h' : (fun i ↦ (s (a i)).c) = c ∘ a := funext fun i ↦ hs (a i)
    have ht' : Tendsto (fun i ↦ (s (a i)).c) atTop (𝓝 (firstEven w.stable)) :=
      h'.symm ▸ ht.comp ha.tendsto_atTop
    have hp := retained_pos w (s := s ∘ a) ht' hr
      (Eventually.of_forall fun i ↦ hchart (a i))
    refine ⟨⟨w,h,s ∘ a,fun i ↦ hchart (a i),d,fun i ↦ hd (ψ i),?_,?_,ht',
      θ,⟨hp,hθ⟩,hr,b,hb,hlim⟩,rfl⟩
    · exact h'.symm ▸ hm.comp ha
    · intro i
      exact (hs (a i)).symm ▸ hc (a i)
  · push Not at hchart
    obtain ⟨i,hi⟩ := hchart
    exact Or.inl ⟨s i,(hs i).symm ▸ hc i,hi⟩

end Run
end
end SPR.N8.Shift
