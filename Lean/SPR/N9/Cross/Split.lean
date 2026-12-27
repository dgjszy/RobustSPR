import SPR.N8.Certificate.Positive
import SPR.N8.Certificate.Degree

/-!
# Clearing one variable after a positive fractional substitution
-/

namespace SPR.N9.Cross

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue

namespace Split

/-- Homogenization in one coordinate with a tracked denominator degree. -/
structure Term where
  top : Expr
  deg : ℕ

def plus (op : Expr → Expr → Expr) (d : Expr) (s t : Term) : Term :=
  ⟨op (Degree.push s.top d (t.deg - s.deg)) (Degree.push t.top d (s.deg - t.deg)),
    max s.deg t.deg⟩

def changeAt (i : ℕ) (a b : Expr) : Expr → Term
  | .var j => if j = i then ⟨a,1⟩ else ⟨.var j,0⟩
  | .num j => ⟨.num j,0⟩
  | .natCast j => ⟨.natCast j,0⟩
  | .intCast j => ⟨.intCast j,0⟩
  | .neg s => let u := changeAt i a b s; ⟨.neg u.top,u.deg⟩
  | .add s t => plus .add b (changeAt i a b s) (changeAt i a b t)
  | .sub s t => plus .sub b (changeAt i a b s) (changeAt i a b t)
  | .mul s t =>
    let u := changeAt i a b s
    let v := changeAt i a b t
    ⟨.mul u.top v.top,u.deg + v.deg⟩
  | .pow s j => let u := changeAt i a b s; ⟨.pow u.top j,u.deg * j⟩

theorem change_spec (i : ℕ) (a b : Expr) (x y : ℕ → ℝ)
    (h : value y a = x i * value y b) (h₀ : ∀ j, j ≠ i → y j = x j) (e : Expr) :
    value y (changeAt i a b e).top = value x e * value y b ^ (changeAt i a b e).deg := by
  induction e with
  | var j =>
    by_cases he : j = i
    · subst j
      simpa [changeAt,value] using h
    · simp [changeAt,he,value,h₀ j he]
  | num i | natCast i | intCast i => simp [value,changeAt]
  | neg e ih => simp [changeAt,value,ih]
  | add e f ih jh | sub e f ih jh =>
    have key (m n : ℕ) : m + (n - m) = max m n := by omega
    simp only [changeAt,plus,value,Degree.push_eq,ih,jh,mul_assoc,← pow_add,
      key,add_mul,sub_mul]
    simp [max_comm]
  | mul e f ih jh =>
    simp only [changeAt,value,ih,jh,pow_add]
    ac_rfl
  | pow e n ih => simp [changeAt,value,ih,pow_mul,mul_pow]

end Split
end
end SPR.N9.Cross

