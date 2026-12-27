import SPR.N8.Grid33.Bands

/-!
# All physical roots at the limiting translated box
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


variable {K : Box 8}

/-- The lower even axis starts at zero. The other thirteen roots
are positive and strictly ordered across both parities. -/
structure Physical (u : Shift.Run K) where
  ρ : ℝ
  η : ℝ
  ξ : ℝ
  π : ℝ
  i : ℝ
  A : ℝ
  k : ℝ
  Y : ℝ
  γ : ℝ
  n : ℝ
  N : ℝ
  δ : ℝ
  O : ℝ
  rp : 0 < ρ
  re : ρ < η
  ex : η < ξ
  xp : ξ < π
  pi : π < i
  iA : i < A
  Ak : A < k
  kY : k < Y
  Yg : Y < γ
  gn : γ < n
  nN : n < N
  Nd : N < δ
  dO : δ < O
  e₂ : u.A.eval i = 0
  e₃ : u.A.eval Y = 0
  e₄ : u.A.eval O = 0
  f₁ : u.F.eval ρ = 0
  f₂ : u.F.eval π = 0
  f₃ : u.F.eval γ = 0
  f₄ : u.F.eval δ = 0
  h₁ : (u.H false).eval η = 0
  h₂ : (u.H false).eval k = 0
  h₃ : (u.H false).eval n = 0
  g₁ : (u.H true).eval ξ = 0
  g₂ : (u.H true).eval A = 0
  g₃ : (u.H true).eval N = 0

/-- Retaining just a fraction of the even width changes the upper roots.
Their locations follow from four disjoint strict sign changes. -/
theorem physical (u : Shift.Run K) : Nonempty (Physical u) := by
  let m := mark u
  have h₀ : 0 < m 1 false := mark_pos _ _ _ (by decide)
  have h₁ : m 1 false < m 1 true := mark_lt _ (by decide)
  have h₂ : m 1 true < m 2 false := mark_lt _ (by decide)
  have h₃ : m 2 false < m 3 true := mark_lt _ (by decide)
  have h₄ : m 3 true < m 3 false := mark_lt _ (by decide)
  have h₅ : m 3 false < m 4 false := mark_lt _ (by decide)
  have h₆ : m 4 false < m 5 false := mark_lt _ (by decide)
  have h₇ : m 5 false < m 5 true := mark_lt _ (by decide)
  have h₈ : m 5 true < m 6 false := mark_lt _ (by decide)
  have hi := (h₀.trans h₁).trans h₂
  have hy := ((hi.trans h₃).trans h₄).trans h₅
  have ho := ((hy.trans h₆).trans h₇).trans h₈
  obtain ⟨ρ,hr,he,hr'⟩ := (upperForm u).down h₀ u.upper_zero
    (upperSign u 1 (by decide) false)
  obtain ⟨π,hx,hπ,hπ'⟩ := (upperForm u).root h₂ (upperSign u 1 (by decide) true)
    (higher u 2 (by decide) hi)
  obtain ⟨γ,hY,hγ,hγ'⟩ := (upperForm u).down h₆ (higher u 4 (by decide) hy)
    (upperSign u 5 (by decide) false)
  obtain ⟨δ,hN,hδ,hδ'⟩ := (upperForm u).root h₈ (upperSign u 5 (by decide) true)
    (higher u 6 (by decide) ho)
  exact ⟨⟨ρ,m 1 false,m 1 true,π,m 2 false,m 3 true,m 3 false,m 4 false,γ,
    m 5 false,m 5 true,δ,m 6 false,hr,he,h₁,hx,hπ,h₃,h₄,h₅,hY,hγ,h₇,hN,hδ,
    lower u 2 (by decide),lower u 4 (by decide),lower u 6 (by decide),
    hr',hπ',hγ',hδ',odd u 1 (by decide) false,odd u 3 (by decide) false,
    odd u 5 (by decide) false,odd u 1 (by decide) true,odd u 3 (by decide) true,
    odd u 5 (by decide) true⟩⟩

end
end SPR.N8.Grid33
