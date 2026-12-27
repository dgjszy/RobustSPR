import SPR.N9.Cross.Cone

/-!
# Two gaps with a single common denominator
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

open Split

/-- The two free gaps are variables 3 and 4. We do not clear two powers
of the denominator when they occur in a sum. -/
def spread (a d : Expr) : Expr → Term
  | .var j => if j = 3 ∨ j = 4 then ⟨a * .var j,1⟩ else ⟨.var j,0⟩
  | .num j => ⟨.num j,0⟩
  | .natCast j => ⟨.natCast j,0⟩
  | .intCast j => ⟨.intCast j,0⟩
  | .neg s => let u := spread a d s; ⟨.neg u.top,u.deg⟩
  | .add s t => plus .add d (spread a d s) (spread a d t)
  | .sub s t => plus .sub d (spread a d s) (spread a d t)
  | .mul s t =>
    let u := spread a d s
    let v := spread a d t
    ⟨.mul u.top v.top,u.deg + v.deg⟩
  | .pow s j => let u := spread a d s; ⟨.pow u.top j,u.deg * j⟩

theorem spread_spec (a d : Expr) (x y : ℕ → ℝ)
    (h : ∀ j, j = 3 ∨ j = 4 → value y a * y j = x j * value y d)
    (h₀ : ∀ j, ¬ (j = 3 ∨ j = 4) → y j = x j) (e : Expr) :
    value y (spread a d e).top = value x e * value y d ^ (spread a d e).deg := by
  induction e with
  | var j =>
    by_cases he : j = 3 ∨ j = 4
    · simp only [spread,if_pos he,pow_one]
      exact h j he
    · simp [spread,he,value,h₀ j he]
  | num i | natCast i | intCast i => simp [value,spread]
  | neg e ih => simp [spread,value,ih]
  | add e f ih jh | sub e f ih jh =>
    have key (m n : ℕ) : m + (n - m) = max m n := by omega
    simp only [spread,plus,value,Degree.push_eq,ih,jh,mul_assoc,← pow_add,
      key,add_mul,sub_mul]
    simp [max_comm]
  | mul e f ih jh =>
    simp only [spread,value,ih,jh,pow_add]
    ac_rfl
  | pow e n ih => simp [spread,value,ih,pow_mul,mul_pow]

def room : Expr := N 1 + N 2 * (.var 1 + .var 2 : Expr)
def base : Expr := N 2 * (N 1 + .var 3 + .var 4 : Expr)
def chart (e : Expr) := (spread room base e).top

end
end SPR.N9.PairCone
