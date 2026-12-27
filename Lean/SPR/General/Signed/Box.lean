import SPR.General.Leading
import SPR.General.Lift.Reversal

/-!
# Independent intervals with real endpoints of either sign

Membership checks all n+1 coordinates before imposing an exact-degree
condition. Stability of the box requires every choice, even one with
a potentially vanishing leading coefficient, to have the prescribed
order and all roots in the open left half-plane.
-/

namespace SPR.General

open Polynomial WideBoxes

/-- Unrestricted real lower and upper endpoints, in increasing power order. -/
structure RealBox (n : ℕ) where
  lower : Fin (n + 1) → ℝ
  upper : Fin (n + 1) → ℝ
  ordered : ∀ j, lower j ≤ upper j

namespace RealBox

variable {n : ℕ} {a b : ℝ[X]} (K : RealBox n)

/-- All independent choices, even if the last coordinate vanishes. -/
def Contains (a : ℝ[X]) : Prop :=
  a.natDegree ≤ n ∧ ∀ j : Fin (n + 1), K.lower j ≤ a.coeff j ∧ a.coeff j ≤ K.upper j

/-- The top coefficient is never zero, including in degree zero. -/
def Stable : Prop :=
  ∀ a, K.Contains a → a.coeff n ≠ 0 ∧ IsHurwitz a

/-- One common numerator, at every finite frequency. -/
def Works (b : ℝ[X]) : Prop :=
  ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- Require exact degree. -/
def Solved : Prop := ∃ b : ℝ[X], b.natDegree = n ∧ K.Works b

theorem member (c : Fin (n + 1) → ℝ) (hc : ∀ j, K.lower j ≤ c j ∧ c j ≤ K.upper j) :
    K.Contains (polynomial c) :=
  ⟨polynomial_degree_le c, fun j ↦ by rw [polynomial_coeff]; exact hc j⟩

/-- Changing every sign reverses all interval endpoints. -/
def opposite : RealBox n where
  lower j := -K.upper j
  upper j := -K.lower j
  ordered j := neg_le_neg (K.ordered j)

@[simp] theorem opposite_opposite : K.opposite.opposite = K := by
  cases K
  simp [opposite]

@[simp] theorem mem_opposite : K.opposite.Contains (-a) ↔ K.Contains a := by
  simp only [opposite, Contains, natDegree_neg, coeff_neg, neg_le_neg_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_comm

@[simp] theorem support_opposite (i : Fin (n + 1)) :
    K.opposite.lower i < K.opposite.upper i ↔ K.lower i < K.upper i :=
  neg_lt_neg_iff

variable {K}

theorem Stable.degree (hs : K.Stable) (ha : K.Contains a) : a.natDegree = n :=
  ha.1.antisymm (le_natDegree_of_ne_zero (hs a ha).1)

/-- If the leading interval contained zero, setting just that coordinate
to zero would contradict the full-box order assumption. -/
theorem Stable.sign (hs : K.Stable) :
    0 < K.lower (Fin.last n) ∨ K.upper (Fin.last n) < 0 := by
  by_contra! h
  let c := Function.update K.lower (Fin.last n) 0
  have hm : K.Contains (polynomial c) := by
    apply K.member
    intro j
    by_cases hj : j = Fin.last n
    · simpa [c, hj] using h
    · simp only [c, Function.update_of_ne hj]
      exact ⟨le_rfl, K.ordered j⟩
  apply (hs _ hm).1
  change (polynomial c).coeff (Fin.last n : ℕ) = 0
  rw [polynomial_coeff]
  simp [c]

theorem Stable.positive (hs : K.Stable) (hp : 0 < K.lower (Fin.last n)) :
    ∀ j, 0 < K.lower j := by
  have ha := K.member K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hd := hs.degree ha
  have hl : 0 < (polynomial K.lower).leadingCoeff := by
    rw [leadingCoeff, hd]
    change 0 < (polynomial K.lower).coeff (Fin.last n : ℕ)
    rwa [polynomial_coeff]
  intro j
  have hj := Hurwitz.hurwitz_coeff_pos (hs _ ha).2 hl j.val
    ((Nat.le_of_lt_succ j.isLt).trans_eq hd.symm)
  rwa [polynomial_coeff] at hj

theorem Stable.opposite (hs : K.Stable) : K.opposite.Stable := by
  intro a ha
  have hh := hs (-a) (by simpa using (K.opposite.mem_opposite (a := a)).mpr ha)
  simpa [IsHurwitz, Polynomial.IsRoot] using hh

theorem Works.opposite (hb : K.Works b) : K.opposite.Works (-b) := by
  intro a ha w
  have h := hb (-a) (by simpa using (K.opposite.mem_opposite (a := a)).mpr ha) w
  simpa [ratioRe, div_neg, neg_div] using h

theorem works_opposite : K.opposite.Works (-b) ↔ K.Works b :=
  ⟨fun h ↦ by simpa using h.opposite, Works.opposite⟩

theorem solved_opposite : K.opposite.Solved ↔ K.Solved := by
  constructor
  · rintro ⟨b, hd, hb⟩
    exact ⟨-b, by rwa [natDegree_neg], by simpa using hb.opposite⟩
  · rintro ⟨b, hd, hb⟩
    exact ⟨-b, by rwa [natDegree_neg], hb.opposite⟩

/-- Forgetting endpoint positivity retains all physical members. -/
def ofRaw (J : RawBox n) : RealBox n := ⟨J.lower, J.upper, J.ordered⟩

theorem ofRaw_mem {J : RawBox n} : (ofRaw J).Contains a ↔ J.Contains a := by
  constructor
  · rintro ⟨hd, hc⟩
    have ht : 0 < a.coeff n := (J.positive _).trans_le (hc (Fin.last n)).1
    exact ⟨hd.antisymm (le_natDegree_of_ne_zero ht.ne'), hc⟩
  · exact fun h ↦ ⟨h.1.le, h.2⟩

theorem ofRaw_stable {J : RawBox n} : (ofRaw J).Stable ↔ J.Stable := by
  constructor
  · exact fun h _ ha ↦ (h _ (ofRaw_mem.mpr ha)).2
  · intro h a ha
    have hm := ofRaw_mem.mp ha
    exact ⟨((J.positive _).trans_le (hm.2 (Fin.last n)).1).ne', h a hm⟩

theorem ofRaw_solved {J : RawBox n} : (ofRaw J).Solved ↔ J.Solved := by
  simp only [Solved, Works, RawBox.Solved, ofRaw_mem]

end RealBox
end SPR.General
