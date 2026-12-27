import SPR.N9.Separated.Sides
import SPR.General.Split.Stability

/-!
# Transport of all three local separators

A signed cut inequality is strict on every actual coefficient row.
This equivalent formulation lets compactness handle arbitrary degeneracy.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

open General.Split

abbrev Triple := Fin 3 → ℝ

def component (p : Fin 2) (v : Vec) (t : ℝ) := if p = 0 then E v t else O v t

def reads (p : Fin 2) (u : Fin 6 → ℝ) (t : ℝ) :=
  (axisPoly p.val (polynomial u)).eval t

structure Cuts (L : RawBox 5) (x : Triple) : Prop where
  pos : ∀ i, 0 < x i
  mono : StrictMono x
  side : ∀ (i : Fin 3) (p : Fin 2) (u : Fin 6 → ℝ),
    L.Contains (polynomial u) → 0 < sign p.val i.val * reads p u (x i)

theorem choose_cuts {L : RawBox 5} (hs : L.Stable) : ∃ x, Cuts L x := by
  obtain ⟨x,hx,hm,h⟩ := rational_cuts (by decide) hs
  let G : Grid ℝ 3 0 := ⟨fun i ↦ x i, 0, 0⟩
  have hr : G.Regular :=
    ⟨fun i ↦ Rat.cast_pos.mpr (hx i), fun i j hij ↦ Rat.cast_lt.mpr (hm hij),
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  refine ⟨G.d, hr.1, hr.2.1, fun i p u hu ↦ ?_⟩
  have hp := Nat.le_of_lt_succ p.isLt
  exact (h 0 0 0 p.val hp).signed (by decide) hp hr hu i

theorem tube {X : Type} [TopologicalSpace X] {D : Set X} (hd : IsCompact D)
    {U : Set (ℝ × X)} (ho : IsOpen U) (h : ∀ v ∈ D, ((0 : ℝ), v) ∈ U) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ v ∈ D, (s,v) ∈ U := by
  have he : ({0} : Set ℝ) ×ˢ D ⊆ U := by
    rintro ⟨s,v⟩ ⟨hs,hv⟩
    have : s = 0 := hs
    subst s
    exact h v hv
  obtain ⟨V,W,hV,_,hv,hw,hm⟩ := generalized_tube_lemma isCompact_singleton hd ho he
  filter_upwards [hV.mem_nhds (hv (Set.mem_singleton (0 : ℝ)))] with s hs
  exact fun v hd ↦ hm ⟨hs, hw hd⟩

theorem tube_sign {P : ℝ → Vec → ℝ}
    (hc : Continuous fun z : ℝ × Vec ↦ P z.1 z.2)
    (h : ∀ v ∈ Icc K.lower K.upper, 0 < P 0 v) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ v ∈ Icc K.lower K.upper, 0 < P s v :=
  tube (D := Icc K.lower K.upper) (U := {x | 0 < P x.1 x.2})
    isCompact_Icc (isOpen_lt (continuous_const (y := (0 : ℝ))) hc) h

theorem stability {h : ℝ} (hp : 0 < h) {d : Fin 7 → ℝ}
    (hd : ∀ i, 0 < d i) (hm : StrictMono d)
    (ht : ∀ i : Fin 7, ∀ p : Fin 2, ∀ v ∈ Icc K.lower K.upper,
      0 < sign p.val i.val * component p (shrink h v) (d i)) :
    (family K hp).Stable := by
  let G : Grid ℝ 7 0 := ⟨d,0,0⟩
  have hg : G.Regular := ⟨hd, hm, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have H (p : Fin 2) : Split.Separated G (family K hp) p.val := by
    intro i
    let r := -sign (R := ℝ) p.val i.val
    have hr : |r| ≤ 1 := by simp [r, abs_sign]
    have ha := point_mem (family K hp) hr hr
    obtain ⟨v,hv,hc⟩ := recover ha
    have he : component p (shrink h v) (d i) =
        (axisPoly p.val (point (family K hp) r r)).eval (d i) := by
      have hh := axes ha.1.le hc (d i)
      fin_cases p
      · exact hh.1.symm
      · exact hh.2.symm
    have h₁ := ht i p v hv
    have hp' := Nat.le_of_lt_succ p.isLt
    have h₂ : sign (R := ℝ) p.val i.val * r = -1 := by
      unfold r sign
      rw [mul_neg, ← mul_pow]
      norm_num
    rw [he, point_eval (by decide) hp', ite_self, mul_add, ← mul_assoc, h₂,
      neg_one_mul, ← sub_eq_add_neg] at h₁
    exact h₁
  exact stable_of_separated (by decide) hg (H 0) (H 1)

end
end SPR.N9.Separated
