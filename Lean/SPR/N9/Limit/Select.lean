import SPR.N9.Limit.Sample
import Mathlib.Data.Nat.Nth

/-!
# Select the same surviving cut pattern and all ten finite positions
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

open Metric

structure Run (K : Box 9) (b : ℝ[X]) where
  base : Reference K b
  s : ℕ → Sample K
  inside : ∀ j, (s j).c < start base
  d : Pattern
  repeats : ∀ j, (s j).d = d
  tend_c : Tendsto (fun j ↦ (s j).c) atTop (𝓝 (start base))
  r : ℝ
  hr : r ∈ Icc (0 : ℝ) 1
  tend_r : Tendsto (fun j ↦ (s j).r) atTop (𝓝 r)
  f : RowSpace 9
  unit : ‖f‖ = 1
  tend_f : Tendsto (fun j ↦ (s j).f) atTop (𝓝 f)
  t : Fin 10 → ℝ
  tend_t : ∀ i, Tendsto (fun j ↦ (s j).t i) atTop (𝓝 (t i))

namespace Run

variable (u : Run K b)

theorem mem (E : Exclusion) : u.d ∈ E.remaining := by
  rw [← u.repeats 0]
  exact E.mem (u.s 0).R

theorem positive : u.d.chart = .positive := by
  rw [← u.repeats 0]
  exact (u.s 0).pos

theorem nonneg (i : Fin 10) : 0 ≤ u.t i :=
  ge_of_tendsto (u.tend_t i) (Eventually.of_forall fun j ↦ ((u.s j).tp i).le)

theorem mono : Monotone u.t :=
  fun i k hik ↦ le_of_tendsto_of_tendsto (u.tend_t i) (u.tend_t k)
    (Eventually.of_forall fun j ↦ (u.s j).mono.monotone hik)

private theorem repeat_word (s : ℕ → Sample K) :
    ∃ p : Pattern, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, (s (φ n)).d = p := by
  let I := initial.toFinset
  have hh : ∃ᶠ n in atTop, ∃ p ∈ I, (s n).d = p :=
    Frequently.of_forall fun n ↦
      ⟨_,List.mem_toFinset.mpr (mem_initial.mpr (s n).R.accepted),rfl⟩
  obtain ⟨p,_,hp⟩ := (frequently_exists_finset I).mp hh
  have hi := Nat.frequently_atTop_iff_infinite.mp hp
  exact ⟨p,_,Nat.nth_strictMono hi,Nat.nth_mem_of_infinite hi⟩

theorem select (R : Realization K b d) (hp : d.chart = .positive) :
    ∃ u : Run K b, u.base = R.ref := by
  obtain ⟨c,_,hc,ht⟩ := exists_seq_strictMono_tendsto' (start_pos R.ref)
  choose s hs using fun i ↦ Sample.exists_at R hp (hc i).1 (hc i).2
  obtain ⟨p,φ,hφ,hp⟩ := repeat_word s
  let U := root R.ref.stable true false 3
  let S := Icc (0 : ℝ) 1 ×ˢ sphere (0 : RowSpace 9) 1 ×ˢ
    Icc (0 : Fin 10 → ℝ) (fun _ ↦ U)
  have hS : IsCompact S := isCompact_Icc.prod ((isCompact_sphere _ _).prod isCompact_Icc)
  let x (i : ℕ) := ((s (φ i)).r,(s (φ i)).f,(s (φ i)).t)
  have hx (i : ℕ) : x i ∈ S := by
    let v := s (φ i)
    refine ⟨⟨v.hr.le,v.cap⟩,?_,fun j ↦ (v.tp j).le,fun j ↦ ?_⟩
    · simpa [mem_sphere,dist_zero_right] using v.unit
    exact ((lt_add_of_pos_right (v.t j) v.hc).trans (v.bounded R.ref j)).le
  obtain ⟨⟨r,f,t⟩,⟨hr,hf,_⟩,ψ,hψ,hl⟩ := hS.tendsto_subseq hx
  let a := φ ∘ ψ
  have ha := hφ.comp hψ
  have he : (fun i ↦ (s (a i)).c) = c ∘ a := funext fun i ↦ hs (a i)
  refine ⟨⟨R.ref,s ∘ a,fun i ↦ (hs (a i)).symm ▸ (hc (a i)).2,
    p,fun i ↦ hp (ψ i),?_,r,hr,hl.fst_nhds,f,?_,hl.snd_nhds.fst_nhds,t,
    tendsto_pi_nhds.mp hl.snd_nhds.snd_nhds⟩,rfl⟩
  · exact he.symm ▸ ht.comp ha.tendsto_atTop
  simpa [mem_sphere,dist_zero_right] using hf

end Run

end
end SPR.N9.Limit

