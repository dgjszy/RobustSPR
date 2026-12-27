import SPR.N8.Stack.Points

/-!
# A pointwise rational reading of the five-rate polynomial
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 exact_val val below above Exact)

theorem power {q : Fr} {x : ℝ} (h : Exact q x) (i : ℕ) : Exact (q ^ i) (x ^ i) :=
  ⟨h.1.pow i,h.2.pow i⟩

theorem times {p q : Fr} {x y : ℝ} (h : Exact p x) (k : Exact q y) :
    Exact (p * q) (x * y) := ⟨h.1.mul k.1,h.2.mul k.2⟩

theorem plus {p q : Fr} {x y : ℝ} (h : Exact p x) (k : Exact q y) :
    Exact (p + q) (x + y) := ⟨h.1.add k.1,h.2.add k.2⟩

theorem minus {p q : Fr} {x y : ℝ} (h : Exact p x) (k : Exact q y) (he : y ≤ x) :
    Exact (p - q) (x - y) := ⟨h.1.sub k.2 he,h.2.sub k.1 he⟩

theorem ex1 : Exact 1 1 := ⟨l1,h1⟩
theorem ex2 : Exact 2 2 := ⟨l2,h2⟩
theorem ex4 : Exact 4 4 := ⟨l4,h4⟩

theorem tangent_false {a b c s : Fr} {x y z u : ℝ}
    (ha : Exact a x) (hb : Exact b y) (hc : Exact c z) (hs : Exact s u)
    (ht : u ≤ 1) (hp : 1 < 2 * (x + y) + z) (h : Stack.tangent x y z u) :
    tangent a b c s = false := by
  have h₀ := minus ex1 hs ht
  have w := times ex2 (plus ha hb)
  have p := plus w hc
  have e₀ := plus (plus (power ha 2) (times (times ex4 ha) hb)) (power hb 2)
  have e := plus e₀ (times w hc)
  have f₀ := times (times (times ex2 ha) hb) (plus ha hb)
  have f := plus f₀ (times e₀ hc)
  have j := power (times ha hb) 2
  have g := plus j (times f₀ hc)
  have v := plus (plus (plus (times e (power hs 3))
    (times (times f h₀) (power hs 2))) (times (times g (power h₀ 2)) hs))
    (times (times j hc) (power h₀ 3))
  have h₁ := (times (minus p ex1 hp.le) (plus (times p (power hs 4)) (times h₀ v))).2
  have h₂ := (times hs v).1
  exact Bool.or_eq_false_iff.mpr ⟨p.2.reject l1 hp,h₁.reject h₂ h⟩

end Test

end
end SPR.N8.Stack
