import SPR.N9.Menu66.Big

/-!
# The lower chart uses the positive slack in the signed contact
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66 Middle66 Set
open Cross.Cone (N)
variable {G : Gaps}
variable (S : Model G) (hn : gamma G S.a₀ ≤ 0)

def c (G : Gaps) := 2*(1+G.q)-coord G
def n (G : Gaps) := 2*(1+G.q)*(1-G.q)
def pole (G : Gaps) := J G-G.i/(2*(1-G.q)^2)
def s (G : Gaps) := W G/pole G
def b (G : Gaps) := G.V/(pole G-W G)

theorem np (G : Gaps) : 0 < n G :=
  mul_pos (mul_pos (by norm_num) (add_pos one_pos G.qp)) (sub_pos.mpr G.q1)

theorem pole_eq (G : Gaps) : G.q*c G = n G*pole G := by
  have hq := sub_pos.mpr G.q1
  have he := Data.coefficient (G := G)
  unfold pole c n J Late66.r
  field_simp
  linarith only [he]

theorem wp (G : Gaps) : 0 < W G := r_pos G.op₀ G.op

include S hn

theorem v₁ : G.V ≤ 2*time G := by
  rw [time,←mul_div_assoc,le_div_iff₀ (add_pos one_pos G.vp)]
  linarith only [mul_lt_of_lt_one_right G.vp (Neg66.smallV S hn)]

theorem room : W G+G.V < pole G := by
  have h := Neg66.base_pos S hn
  unfold Neg66.base at h
  unfold pole
  linarith only [v₁ S hn,h]

theorem sp : 0 < pole G := (add_pos (wp G) G.vp).trans (room S hn)

theorem sx : G.q*c G*s G = n G*W G := by
  rw [pole_eq,s,mul_assoc,mul_div_cancel₀ _ (sp S hn).ne']

theorem by₁ : G.q*c G*(1-s G)*b G = n G*G.V := by
  rw [mul_sub,mul_one,sx S hn,pole_eq,←mul_sub,b,mul_assoc,
    mul_div_cancel₀ _ (by linarith only [room S hn,G.vp] : pole G-W G ≠ 0)]

theorem price_eq :
    price false G.q (s G) (coord G) (b G) =
      (1-G.q)*(1-G.ω)/G.q*(pole G-W G-G.V) := by
  simp only [price,chart,N,Nat.cast_one,Nat.cast_ofNat,Bool.false_eq_true,if_false]
  change (1-G.q)*c G*(1-s G)*(1-b G)/(n G+G.q*c G*s G) = _
  have hx : 0 < n G+G.q*c G*s G := by
    rw [sx S hn]
    exact add_pos (np G) (mul_pos (np G) (wp G))
  have hh : (1-G.ω)*(n G+G.q*c G*s G) = n G := by
    rw [sx S hn,W,Late66.r]
    have ht := sub_pos.mpr G.op
    field_simp
    ring
  rw [div_mul_eq_mul_div,div_eq_div_iff hx.ne' G.qp.ne']
  have hl := congrArg (fun z => (1-G.q)*(pole G-W G-G.V)*z) hh
  linarith only [hl,congrArg (fun z => (1-G.q)*z) (sx S hn),
    congrArg (fun z => (1-G.q)*z) (by₁ S hn),congrArg (fun z => (1-G.q)*z) (pole_eq G)]

end
end SPR.N9.Menu66
