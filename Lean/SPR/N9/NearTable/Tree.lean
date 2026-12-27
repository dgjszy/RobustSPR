import SPR.N9.NearTable.Box

/-!
# A finite partition checking either the comparison or an incompatible charge
-/

noncomputable section
namespace SPR.N9.NearTable

open PeakCone

inductive Axis where
  | width | ratio | gap

def Axis.update (i : Axis) (f : Range → Range) (p : Box) : Box :=
  match i with
  | .width => {p with c := f p.c}
  | .ratio => {p with b := f p.b}
  | .gap => {p with m := f p.m}

theorem Axis.cover (i : Axis) {p : Box} {C u m w : ℝ} (h : p.Has C u m w) :
    (i.update left p).Has C u m w ∨ (i.update right p).Has C u m w := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  cases i with
  | width =>
    exact (halves h₀).imp (fun h => ⟨h,h₁,h₂,h₃⟩) (fun h => ⟨h,h₁,h₂,h₃⟩)
  | ratio =>
    exact (halves h₁).imp (fun h => ⟨h₀,h,h₂,h₃⟩) (fun h => ⟨h₀,h,h₂,h₃⟩)
  | gap =>
    exact (halves h₂).imp (fun h => ⟨h₀,h₁,h,h₃⟩) (fun h => ⟨h₀,h₁,h,h₃⟩)

inductive Tree where
  | main
  | other
  | cut (i : Axis) (l r : Tree)

def Tree.check (a b : Test) : Tree → Box → Bool
  | .main,p => p.check a
  | .other,p => p.check b
  | .cut i l r,p => l.check a b (i.update left p) && r.check a b (i.update right p)

theorem Tree.good {t : Tree} {a b : Test} {p : Box} {C u m w : ℝ}
    (h : t.check a b p) (hp : p.Has C u m w) :
    0 ≤ form a C u m w ∨ 0 ≤ form b C u m w := by
  induction t generalizing p with
  | main => exact Or.inl (p.good h hp)
  | other => exact Or.inr (p.good h hp)
  | cut i l r hl hr =>
    rw [check,Bool.and_eq_true] at h
    exact (i.cover hp).elim (hl h.1) (hr h.2)

def unit : Range := ⟨0,1,1⟩
def box (c : Range) (w : Range := unit) : Box := ⟨c,unit,unit,w⟩

def tiny : Range := ⟨0,13,20⟩
def core : Range := ⟨13,45,20⟩
def short : Range := ⟨13,24,20⟩
def middle : Range := ⟨12,15,10⟩
def upper : Range := ⟨6,9,4⟩
def ray : Range := ⟨9,0,4⟩
def eighth : Range := ⟨1,8,8⟩
def fourth : Range := ⟨1,4,4⟩
def third : Range := ⟨1,3,3⟩

end SPR.N9.NearTable
end
