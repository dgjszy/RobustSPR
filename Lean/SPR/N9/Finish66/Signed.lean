import SPR.N9.Finish66.First

/-!
# Use both affine tests at a nonpositive rate and the true cut otherwise
-/
namespace SPR.N9.Finish66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
open Short66 (z zY)
open Cap66 (k n₀ n₁ rate cut kp)
open Cross.Cone (N)
variable {G : Gaps} (S : Model G)

theorem npos (G : Gaps) : 0 < n₀ G := by
  unfold n₀
  linarith only [mul_lt_of_lt_one_left G.yp (G.xy.trans G.y1),
    mul_lt_of_lt_one_left (sub_pos.mpr G.y1)
      (show G.ℓ-charge G < 1 by linarith only [G.l1, charge_nn (G := G)]),G.y1]

theorem two (G : Gaps) : (point G).a₂ = 6*n₀ G := by
  rw [Box.a₂,X,Y,T]
  norm_num [N,n₀]
  ring

theorem base (G : Gaps) : (point G).b₂ = 6*(k G-charge G) := by
  rw [Box.b₂,D]
  norm_num [N]
  ring

theorem four (G : Gaps) :
    (point G).a₄ = 3*Power66.U G.ℓ*(1-G.H)*n₁ G := by
  rw [Box.a₄,X,Y,W_eq,P]
  norm_num [N,n₁,Cap66.cut,C,r,point]
  have := sub_pos.mpr G.h1
  have := sub_pos.mpr G.l1
  have := Power66.two G
  unfold Power66.U
  field_simp
  ring

include S

theorem at_two (h : rate G ≤ 0) : Good G (point G).a₂ (point G).b₂ := by
  rw [two,base]
  exact transport S (mul_pos (by norm_num) (npos G)) (by linarith only [Cap66.easy S h])

theorem at_three (h : rate G ≤ 0) : Good G (point G).a₃ (point G).b₃ := by
  rw [Box.a₃,Box.b₃,two,base,W_eq,P]
  norm_num [N,point]
  have := Power66.up G
  have := npos G
  have hh := mul_lt_mul_of_pos_left (Cap66.hard S h) (Power66.up G)
  apply transport S (by positivity)
  field_simp at hh
  linarith only [hh]

theorem at_four (h : 0 < rate G) (ht : 0 < n₁ G) : Good G (point G).a₄ (point G).b₄ := by
  rw [four,Box.b₄,D,W_eq]
  have hi := mul_pos (Power66.up G) (sub_pos.mpr G.h1)
  exact transport S (by linarith only [mul_pos hi ht]) (by
    norm_num [N,point]
    linarith only [mul_lt_mul_of_pos_left (Cap66.pos_bound S h) hi])

end
end SPR.N9.Finish66
