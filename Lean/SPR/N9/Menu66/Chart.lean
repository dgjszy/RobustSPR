import SPR.N9.Menu66.Edge

/-!
# One interface for the two physical coordinate choices
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66 Middle66 Set
open Cross.Cone (N)
variable {G : Gaps}

def bonus (big : Bool) (q : ℝ) := if big then (1-q)^4 else 0
def price (big : Bool) (q s z b : ℝ) :=
  (chart big false q s z b).Q/(chart big false q s z b).D

structure Data (G : Gaps) where
  big : Bool
  s : ℝ
  b : ℝ
  fit : Fits big G.q
  s₁ : s ∈ Icc (0:ℝ) 1
  b₁ : b ∈ Icc (0:ℝ) 1
  z₁ : coord G ∈ Icc (0:ℝ) 1
  pole : (chart big false G.q s (coord G) b).o = G.ω
  origin : (chart big false G.q s (coord G) b).v = G.V
  np : 0 < (chart big false G.q s (coord G) b).n
  lp : 0 < (chart big false G.q s (coord G) b).L
  dp : 0 < (chart big false G.q s (coord G) b).D
  above : Neg66.q₀ G.q G.ω G.i G.V ≤ price big G.q s (coord G) b

namespace Data
variable (D : Data G)

def Q := price D.big G.q D.s (coord G) D.b
def e := bonus D.big G.q
def point (h : Bool) := chart D.big h G.q D.s (coord G) D.b

theorem coefficient : G.q*(1-G.q)*coord G = G.i*(1+G.q) := by
  simpa only [Low66.early,N,Nat.cast_one] using scaled G

theorem range (h : Bool) : (D.point h).Range h G.q G.ω G.i G.V := by
  have he := coefficient (G := G)
  refine ⟨rfl,?_,?_,D.origin,D.pole,D.lp,D.np,D.dp,?_,?_⟩
  · simp only [point,chart,N,Nat.cast_one]
  · simp only [point,chart,N,Nat.cast_one,Point.i,he]
    exact mul_div_cancel_right₀ _ (add_pos one_pos G.qp).ne'
  · cases h <;> simp only [point,chart,N,Nat.cast_one,Nat.cast_ofNat,
      Bool.false_eq_true,if_false,if_true,Point.highA] <;> ring
  cases h <;> simp only [point,chart,N,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true,if_false,if_true,Point.highB]

theorem test (h j : Bool) :
    let a := edge h G.q G.ω G.i G.V
    D.Q*(Neg66.K j G.q G.ω G.i G.V a+a*D.e) ≤
    (1+G.q)*Neg66.xi₀ G.q G.ω G.i G.V a := by
  have H := D.range h
  obtain ⟨hr,ha⟩ := (D.point h).gain h H
  have ht := (D.point h).recover j hr
    (box D.big h j ⟨G.qp.le,G.q1.le⟩ D.fit D.s₁ D.z₁ D.b₁)
  rw [ha,H.o_eq,H.v_eq,H.i_eq,H.q_eq] at ht
  have hs : (D.point h).slack = D.e := by simp only [point,chart,e,bonus,N,Nat.cast_one,Nat.cast_zero]
  rw [hs] at ht
  exact ht

end Data

end
end SPR.N9.Menu66
