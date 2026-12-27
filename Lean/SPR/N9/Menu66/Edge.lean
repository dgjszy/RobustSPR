import SPR.N9.Menu66.K

/-!
# The two tested gains are exactly the physical gain bounds
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66 Middle66 Set
open Cross.Cone (N)
variable {G : Gaps}

def lo (q i : ℝ) := i/q
def hi (q o i v : ℝ) := (1+3*v*i)/(1+3*v*q+o*(q-i))
def edge (h : Bool) (q o i v : ℝ) := if h then hi q o i v else lo q i

namespace Point
variable (P : Point ℝ)

def highA := P.r*P.n+3*P.y*P.I
def highB := P.r*(P.n+3*P.y*P.q)*P.L+P.x*(P.q*P.r-P.I)*P.n

theorem highA_eq (hr : 0 < P.r) (hn : 0 < P.n) :
    P.highA = P.r*P.n*(1+3*P.v*P.i) := by
  rw [highA,v,i]
  field_simp

theorem highB_eq (hr : 0 < P.r) (hn : 0 < P.n) (hl : 0 < P.L) :
    P.highB = P.r*P.n*P.L*(1+3*P.v*P.q+P.o*(P.q-P.i)) := by
  rw [highB,v,o,i]
  field_simp

structure Range (h : Bool) (q o i v : ℝ) : Prop where
  q_eq : P.q = q
  r_eq : P.r = 1+q
  i_eq : P.i = i
  v_eq : P.v = v
  o_eq : P.o = o
  lp : 0 < P.L
  np : 0 < P.n
  dp : 0 < P.D
  num : if h then P.A = P.highA else P.A*q = P.I
  den : if h then P.B = P.highB else P.B = P.r*P.L

theorem gain (h : Bool) (H : P.Range h G.q G.ω G.i G.V) :
    P.Regular ∧ P.a = edge h G.q G.ω G.i G.V := by
  have hr : 0 < P.r := H.r_eq.symm ▸ add_pos one_pos G.qp
  have hn := H.np
  have hl := H.lp
  have hv : 0 ≤ P.y := by
    have h' := H.v_eq
    rw [v,div_eq_iff hn.ne'] at h'
    exact h'.symm ▸ (mul_pos G.vp hn).le
  have hg : 0 < P.L-P.x := sub_pos.mpr ((div_lt_one hl).mp (H.o_eq.trans_lt G.op))
  have he := H.num
  have hf := H.den
  have hq := H.q_eq
  have H₁ : P.r = 1+P.q := by rw [hq,H.r_eq]
  have H₂ : 0 < 1-P.q := sub_pos.mpr (hq.trans_lt G.q1)
  cases h
  · simp only [Bool.false_eq_true,if_false] at he hf
    refine ⟨⟨H₁,hr,H₂,hl,hg,hn,hv,hf.symm ▸ mul_pos hr hl,H.dp⟩,?_⟩
    have hi := H.i_eq
    rw [i] at hi
    simp only [edge,Bool.false_eq_true,if_false,lo,a,hf,←hi,←he]
    have := G.qp
    field_simp
  simp only [if_true] at he hf
  rw [highA_eq P hr hn,H.v_eq,H.i_eq] at he
  rw [highB_eq P hr hn hl,H.v_eq,H.i_eq,H.o_eq,hq] at hf
  have hv' := G.vp
  have ht := G.qp
  have hw := G.op₀
  have hi := sub_pos.mpr G.iq
  refine ⟨⟨H₁,hr,H₂,hl,hg,hn,hv,by rw [hf];positivity,H.dp⟩,?_⟩
  simp only [edge,if_true,Menu66.hi,a,he,hf]
  field_simp

end Point

end
end SPR.N9.Menu66
