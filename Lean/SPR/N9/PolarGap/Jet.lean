import SPR.N9.PolarGap.Anchor

/-!
# Third order derivatives at a single point
-/
namespace SPR.N9.PolarGap
noncomputable section

structure Jet where
  v : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  k : ℝ → ℝ

namespace Jet
variable {F G : Jet} {t : ℝ}

structure At (F : Jet) (t : ℝ) : Prop where
  first : HasDerivAt F.v (F.d t) t
  second : HasDerivAt F.d (F.e t) t
  third : HasDerivAt F.e (F.k t) t

def times (F G : Jet) : Jet where
  v t := F.v t * G.v t
  d t := F.d t * G.v t + F.v t * G.d t
  e t := F.e t * G.v t + 2 * F.d t * G.d t + F.v t * G.e t
  k t := F.k t * G.v t + 3 * F.e t * G.d t + 3 * F.d t * G.e t + F.v t * G.k t

theorem At.times (a : F.At t) (b : G.At t) : (F.times G).At t := by
  refine ⟨a.first.mul b.first,?_,?_⟩
  · convert! (a.second.mul b.first).add (a.first.mul b.second) using 1
    simp only [Jet.times]
    ring
  convert! ((a.third.mul b.first).add ((a.second.const_mul 2).mul b.second)).add
    (a.first.mul b.third) using 1
  simp only [Jet.times]
  ring

def Positive (F : Jet) (t : ℝ) := 0 < F.v t ∧ 0 < F.d t ∧ 0 < F.e t ∧ 0 < F.k t

theorem strong (a : 0 < F.v t) (b : 0 ≤ F.d t) (c : 0 ≤ F.e t)
    (d : 0 ≤ F.k t) (h : G.Positive t) : 0 < (F.times G).k t := by
  obtain ⟨e,f,g,i⟩ := h
  simp only [times]
  positivity

def fall (j : ℝ) : Jet := ⟨fun t => j-t,fun _ => -1,fun _ => 0,fun _ => 0⟩

theorem fall_at (j t : ℝ) : (fall j).At t :=
  ⟨(hasDerivAt_id' t).const_sub j, hasDerivAt_const _ _,hasDerivAt_const _ _⟩

def inv (p t : ℝ) := 1/(p-t)
def double (p : ℝ) : Jet where
  v t := inv p t ^ 2
  d t := 2*inv p t ^ 3
  e t := 6*inv p t ^ 4
  k t := 24*inv p t ^ 5

theorem double_at {p : ℝ} (hp : t < p) : (double p).At t := by
  have h : HasDerivAt (inv p) (inv p t ^ 2) t := by
    convert! ((hasDerivAt_id' t).const_sub p).inv (sub_pos.mpr hp).ne' using 1
    · ext z; simp [inv]
    simp [inv]
  constructor
  · convert! h.pow 2 using 1
    simp only [double]
    ring
  · convert! (h.pow 3).const_mul 2 using 1
    simp only [double]
    ring
  convert! (h.pow 4).const_mul 6 using 1
  simp only [double]
  ring

end Jet
end
end SPR.N9.PolarGap
