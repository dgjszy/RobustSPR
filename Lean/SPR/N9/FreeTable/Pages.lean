import SPR.N9.FreeTable.Formula

/-!
# The seven first-root intervals and the distance charts
-/

noncomputable section
namespace SPR.N9.FreeTable

open SPR.N8 Gram Lean.Grind.CommRing
open scoped SPR.N8.Panels

/-- t=0 means to use T=m, including the second tier. -/
structure Tier where
  t : ℕ
  v : ℕ
  r : ℕ
  k : ℕ
  j : ℕ

def t0 : Tier := ⟨0,1,1,2,1⟩
def t1 : Tier := ⟨0,13,10,1,1⟩
def t2 : Tier := ⟨1,7,4,1,2⟩
def t3 : Tier := ⟨2,19,7,1,4⟩
def t4 : Tier := ⟨4,61,13,1,8⟩
def t5 : Tier := ⟨8,217,25,1,16⟩
def t6 : Tier := ⟨16,817,49,0,1⟩

/-- Range [lo / den,hi / den). A zero hi denotes the unbounded chart. -/
structure Page where
  zone : Zone
  lo : ℕ
  hi : ℕ
  den : ℕ
  cap : ℕ

def small : Page := ⟨.small,4,9,4,1⟩
def large : Page := ⟨.large,9,16,4,1⟩
def short : Page := ⟨.short,13,24,20,8⟩
def first : Page := ⟨.middle,12,15,10,4⟩
def last : Page := ⟨.middle,6,9,4,3⟩
def span (a b : ℕ) : Page := ⟨.large,a,b,1,1⟩

def Tier.args (s : Tier) : Rates Expr :=
  ⟨if s.t = 0 then .var 2 else .natCast s.t,.natCast s.v,.natCast s.r,
    .natCast s.k,.natCast s.j⟩

def Page.distance (p : Page) : Change :=
  let t : Expr := .var 0
  if p.hi = 0 then ⟨0,.natCast p.lo + t,1⟩
  else ⟨0,.natCast p.lo + (.natCast p.hi : Expr) * t,(.natCast p.den : Expr) * (1 + t)⟩

def unit (i : ℕ) : Change :=
  let t : Expr := .var i
  ⟨i,t,1 + t⟩

def Page.tail (p : Page) : Change :=
  let t : Expr := .var 4
  ⟨4,t,(.natCast p.cap : Expr) * (1 + t)⟩

def Page.source (p : Page) (s : Tier) : Row Expr :=
  let u := raw p.zone s.args
  if p.hi = 0 then ⟨u.I - u.J - u.K,0,0⟩ else u

def Page.table (p : Page) (s : Tier) : Row Expr :=
  p.distance.apply ((unit 1).apply ((unit 2).apply ((unit 3).apply (p.tail.apply (p.source s)))))

/-- Split on the last two variables and test the other three by the
proved integer polynomial comparison, including negative deficits. -/
structure Checked (s : Tier) (p : Page) : Prop where
  length : (p.table s).cover 4 5 = true
  width : ∀ a < 5, ((p.table s).atIndex 4 a).cover 3 4 = true
  rows : ∀ a < 5, ∀ b < 4, (((p.table s).atIndex 4 a).atIndex 3 b).run 3 = true

theorem Checked.good {s : Tier} {p : Page} (h : Checked s p) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) : ((p.table s).eval x).Good := by
  apply Row.ofCover h.length _ (hx 4)
  intro a ha
  apply Row.ofCover (h.width a ha) _ (hx 3)
  intro b hb
  exact Row.ofRun (h.rows a ha b hb) hx


end SPR.N9.FreeTable
end
