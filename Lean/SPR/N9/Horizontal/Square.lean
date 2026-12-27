import SPR.N9.Horizontal.Joint

/-!
# The four-cut corner with its true affine factor
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)


open Quintic SPR.General.RadiusBound

def lower := (L.D.P true).coeff 4 * L.H₀.coeff 4

def delta := L.c + L.d + L.j + L.z + L.i₀ + L.k₀ + L.n₀ + L.o₀ -
  2 * (L.a + L.b + L.x + L.y)

def intercept := L.A - L.lower * L.delta

def quart := (X - C L.a)*(X - C L.b)*(X - C L.x)*(X - C L.y)

theorem lower_pos : 0 < L.lower := mul_pos (L.valid.lead _) (L.valid.top _ _)

theorem lower_terms :
    Terms L.R 8 L.lower (L.A - L.lower*(L.c+L.d+L.j+L.z+L.i₀+L.k₀+L.n₀+L.o₀)) := by
  have hA := Terms.lower (natDegree_mul_le.trans
    (Nat.add_le_add (L.valid.deg false) (L.valid.edge false true)))
  rw [coeff_mul_add_eq_of_natDegree_le (L.valid.deg false) (L.valid.edge false true)] at hA
  have hf := Shift.factor (L.valid.z_order true false).injective (L.valid.edge true false)
    (L.valid.root true false)
  rw [nodeProduct,Fin.prod_univ_four] at hf
  have ht := ((((((L.valid.weak_terms true).times L.i₀).times L.k₀).times L.n₀).times L.o₀).times
    0).scale (L.H₀.coeff 4)
  have h₀ := hA.plus ht
  change Terms _ 8 _ _ at h₀
  have hs : Terms L.R 8 L.lower (L.A - L.lower*(L.c+L.d+L.j+L.z+L.i₀+L.k₀+L.n₀+L.o₀)) := by
    unfold R Data.Q lower A c d j z i₀ k₀ n₀ o₀ H₀ F
    simp only [i₀,k₀,n₀,o₀,H₀] at h₀
    rw [show X * L.D.P true * L.D.A true false =
        C ((L.D.A true false).coeff 4) *
          (L.D.P true * (X - C L.i₀) * (X - C L.k₀) * (X - C L.n₀) * (X - C L.o₀) * (X-C 0)) by
      conv => lhs; rw [hf]
      simp only [i₀,k₀,n₀,o₀,map_zero,sub_zero]
      ring]
    simp only [i₀,k₀,n₀,o₀]
    convert h₀ using 1
    · ring
    norm_num [level]
    ring
  exact hs

theorem delta_lift :
    (L.c - L.a) + 2 * (L.c - L.b) + (L.d - L.c) + (L.v - L.c)
      + 3 * (L.j - L.c) - 2 * (L.y - L.c) - (L.x - L.c) < L.delta := by
  unfold delta
  linarith only [L.cz₅,L.aα.trans L.αi₀,L.vk.trans L.kk₀,L.xγ.trans L.γn₀,
    L.jζ.trans (L.ζo.trans L.oo₀)]

theorem delta_normal :
    (L.c - L.a) + (L.u - L.b) + (L.d - L.c) < L.delta := by
  linarith only [L.delta_lift,L.bc,L.uv,L.yj,L.xy₅]

theorem square : L.R = (C L.lower * X + C L.intercept) * L.quart ^ 2 := by
  have hr := quartet L.ab (L.bc.trans (L.cd.trans (L.dh.trans L.hx))) (L.xγ.trans L.γy)
  have hp (i : Fin 4) : 0 < ![L.a,L.b,L.x,L.y] i :=
    L.low.pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.R.eval (![L.a,L.b,L.x,L.y] i) = 0 := by
    fin_cases i
    · exact L.low.zero true false (by decide) (by decide)
    · exact L.high.zero true false (by decide) (by decide)
    · exact L.late.zero true false (by decide) (by decide)
    exact L.last.zero true false (by decide) (by decide)
  obtain ⟨p,hp',hs⟩ := Sheet.divide (m := 1) (L.valid.sheet true false) hr.injective hp hz
  have he : L.R = L.quart^2 * p := by
    simpa only [nodeProduct,Fin.prod_univ_four,quart] using! hp'
  have h₀ : Terms p 0 (p.coeff 1) (p.coeff 0) := ⟨hs.degree,rfl,rfl⟩
  have ht := (((((((h₀.times L.a).times L.b).times L.x).times L.y).times L.a).times
    L.b).times L.x).times L.y
  rw [show p*(X-C L.a)*(X-C L.b)*(X-C L.x)*(X-C L.y)*(X-C L.a)*(X-C L.b)*
      (X-C L.x)*(X-C L.y) = L.R by rw [he,quart]; ring] at ht
  have h₁ : p.coeff 1 = L.lower := ht.top.symm.trans L.lower_terms.top
  have h₂ : p.coeff 0 = L.intercept := by
    have hn := ht.next.symm.trans L.lower_terms.next
    rw [h₁] at hn
    unfold intercept delta
    linarith only [hn]
  rw [he,eq_X_add_C_of_natDegree_le_one hs.degree,h₁,h₂,mul_comm]

theorem lower_eval (t : ℝ) :
    L.R.eval t = (L.lower * t + L.intercept) * ((t-L.a)*(t-L.b)*(t-L.x)*(t-L.y))^2 := by
  rw [L.square]
  simp only [quart,eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_sub]

theorem intercept_pos : 0 < L.intercept := by
  have he : 0 < L.R.eval 0 := by
    simp only [R,Data.Q,eval_mul,eval_X,eval_add,zero_mul,add_zero]
    exact mul_pos (L.valid.start _) (L.valid.initial _ _)
  rw [L.lower_eval,mul_zero,zero_add] at he
  exact pos_of_mul_pos_left he (sq_nonneg _)


end
end SPR.N9.Crown.Layout


