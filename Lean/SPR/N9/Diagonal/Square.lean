import SPR.N9.Diagonal.Top

/-!
# Four distinct interior zeros determine an entire normalized nonic
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


open Quintic SPR.General.RadiusBound

private theorem four {u v : Bool} {a b x y : ℝ}
    (ha : 0 < a) (hab : a < b) (hbx : b < x) (hxy : x < y)
    (ha' : (L.D.Q u v).eval a = 0) (hb' : (L.D.Q u v).eval b = 0)
    (hx' : (L.D.Q u v).eval x = 0) (hy' : (L.D.Q u v).eval y = 0) (t : ℝ) :
    (L.D.Q u v).eval t = L.B * (t+(L.K u -
       (L.c+L.d+L.j+L.z+L.D.z true v 0+L.D.z true v 1+
        L.D.z true v 2+L.D.z true v 3-2*(a+b+x+y)))) * ((t-a)*(t-b)*(t-x)*(t-y))^2 := by
  have hr := quartet hab hbx hxy
  have hp (i : Fin 4) : 0 < ![a,b,x,y] i := ha.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : (L.D.Q u v).eval (![a,b,x,y] i) = 0 := by
    fin_cases i
    · exact ha'
    · exact hb'
    · exact hx'
    exact hy'
  obtain ⟨p,hp',hs⟩ := Sheet.divide (m := 1) (L.valid.sheet u v) hr.injective hp hz
  have he : L.D.Q u v = ((X-C a)*(X-C b)*(X-C x)*(X-C y))^2 * p := by
    simpa only [nodeProduct,Fin.prod_univ_four] using! hp'
  have h₀ : Terms p 0 (p.coeff 1) (p.coeff 0) := ⟨hs.degree,rfl,rfl⟩
  have ht := (((((((h₀.times a).times b).times x).times y).times a).times b).times x).times y
  rw [show p*(X-C a)*(X-C b)*(X-C x)*(X-C y)*(X-C a)*(X-C b)*(X-C x)*(X-C y)
      = L.D.Q u v by rw [he]; ring] at ht
  have h₁ : p.coeff 1 = L.B := ht.top.symm.trans (L.terms u v).top
  have hn := ht.next.symm.trans (L.terms u v).next
  rw [h₁] at hn
  rw [he,eq_X_add_C_of_natDegree_le_one hs.degree,h₁]
  simp only [eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_sub]
  rw [show p.coeff 0 = L.B * (L.K u -
      (L.c+L.d+L.j+L.z+L.D.z true v 0+L.D.z true v 1+L.D.z true v 2+
        L.D.z true v 3-2*(a+b+x+y))) by linarith only [hn]]
  rw [mul_comm,← mul_add]

theorem left_square (t : ℝ) : (L.D.Q true false).eval t =
    L.B * (t+L.g) * ((t-L.a)*(t-L.b)*(t-L.w)*(t-L.y))^2 :=
  L.four L.low.pos L.ab (L.bu.trans (L.uv.trans L.vw)) L.wy
    (L.low.zero true false (by decide) (by decide)) (L.high.zero true false (by decide) (by decide))
    (L.late.zero true false (by decide) (by decide))
    (L.last.zero true false (by decide) (by decide)) t

theorem right_square (t : ℝ) : (L.D.Q false true).eval t =
    L.B * (t+L.m) * ((t-L.u)*(t-L.v)*(t-L.p)*(t-L.q))^2 :=
  L.four L.m₁.pos L.uv (L.vw.trans (L.wy.trans L.yp)) L.pq
    (L.m₁.zero false true (by decide) (by decide)) (L.m₂.zero false true (by decide) (by decide))
    (L.pen.zero false true (by decide) (by decide))
    (L.final.zero false true (by decide) (by decide)) t

end
end SPR.N9.Diagonal.Layout

