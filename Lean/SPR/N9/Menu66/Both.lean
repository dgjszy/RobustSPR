import SPR.N9.Menu66.Small

/-!
# The signed contact admits one of the two closed charts
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66 Middle66 Set
open Cross.Cone (N)
variable {G : Gaps}
variable (S : Model G) (hn : gamma G S.a₀ ≤ 0)

include S hn

theorem small (h : 2*G.q ≤ 1) : Nonempty (Data G) := by
  have hs : s G ∈ Icc (0:ℝ) 1 := ⟨(div_pos (wp G) (sp S hn)).le,
    (div_le_one (sp S hn)).mpr (by linarith only [room S hn,G.vp])⟩
  have hu : 0 < pole G-W G := by linarith only [room S hn,G.vp]
  have hb : b G ∈ Icc (0:ℝ) 1 := ⟨(div_pos G.vp hu).le,
    (div_le_one hu).mpr (by linarith only [room S hn])⟩
  have hl : 0 < n G+G.q*c G*s G := (sx S hn).symm ▸ add_pos (np G) (mul_pos (np G) (wp G))
  refine ⟨⟨false,s G,b G,h,hs,hb,interval S hn,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [chart,Point.o,N,Nat.cast_one,Nat.cast_ofNat,Bool.false_eq_true,if_false]
    change G.q*c G*s G/(n G+G.q*c G*s G) = _
    rw [div_eq_iff hl.ne',sx S hn,W,r]
    have := sub_pos.mpr G.op
    field_simp
    ring
  · simp only [chart,Point.v,N,Nat.cast_one,Nat.cast_ofNat,Bool.false_eq_true,if_false]
    change G.q*c G*(1-s G)*b G/n G = _
    rw [by₁ S hn,mul_div_cancel_left₀ _ (np G).ne']
  · simp only [chart,N,Nat.cast_one,Nat.cast_ofNat,Bool.false_eq_true,if_false]
    exact np G
  · simp only [chart,N,Nat.cast_one,Nat.cast_ofNat,Bool.false_eq_true,if_false]
    exact hl
  · simp only [chart,N,Nat.cast_one,Nat.cast_ofNat,Bool.false_eq_true,if_false]
    exact hl
  rw [price_eq S hn]
  change (1-G.q)*(1-G.ω)/G.q*(J G-W G-G.i/(2*(1-G.q)^2)-2*time G) ≤ _
  apply mul_le_mul_of_nonneg_left _ (Neg66.price_pos G).le
  unfold pole
  linarith only [v₁ S hn]

theorem both : Nonempty (Data G) := by
  rcases le_total (2*G.q) 1 with hl|hl
  · exact small S hn hl
  exact big S hn hl

end
end SPR.N9.Menu66
