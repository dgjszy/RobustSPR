import SPR.N9.Diagonal.Layout

/-!
# Leading terms of both spectra with the same normalization
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


open Quintic SPR.General.RadiusBound

theorem flat_at (v : Bool) : (L.D.A true v).coeff 4 = L.H.coeff 4 := by
  cases v
  · exact L.flat.symm
  rfl

theorem terms (u v : Bool) :
    Terms (L.D.Q u v) 8 L.B
      (L.B * (L.K u - (L.c+L.d+L.j+L.z+L.D.z true v 0+L.D.z true v 1+
        L.D.z true v 2+L.D.z true v 3))) := by
  have hA := Terms.lower (natDegree_mul_le.trans
    (Nat.add_le_add (L.valid.deg false) (L.valid.edge false u)))
  rw [coeff_mul_add_eq_of_natDegree_le (L.valid.deg false) (L.valid.edge false u)] at hA
  have hf := Shift.factor (L.valid.z_order true v).injective (L.valid.edge true v)
    (L.valid.root true v)
  rw [nodeProduct,Fin.prod_univ_four,L.flat_at v] at hf
  let f := L.D.z true v
  have ht := ((((((L.valid.weak_terms true).times (f 0)).times (f 1)).times
    (f 2)).times (f 3)).times 0).scale (L.H.coeff 4)
  have h₀ := hA.plus ht
  change Terms _ 8 _ _ at h₀
  rw [mul_sub,L.K_mul]
  unfold Data.Q
  rw [show X * L.D.P true * L.D.A true v =
      C (L.H.coeff 4) *
        (L.D.P true * (X - C (f 0)) * (X - C (f 1)) * (X - C (f 2)) *
          (X - C (f 3)) * (X-C 0)) by
    conv => lhs; rw [hf]
    simp only [f,map_zero,sub_zero]
    ring]
  convert h₀ using 1
  · unfold B
    ring
  norm_num [level,B,c,d,j,z,f]
  ring

theorem scale : L.K true * L.S ≤ L.K false * L.S₀ := by
  have h := L.valid.widths false 3
  rw [Data.W,coeff_sub,(L.valid.edge_terms false true).next,
    (L.valid.edge_terms false false).next] at h
  apply le_of_mul_le_mul_left _ L.Bp
  rw [← mul_assoc,L.K_mul,← mul_assoc,L.K_mul,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (L.valid.lead _).le
  change 0 ≤ -(L.F.coeff 4)*L.S - -(L.F₀.coeff 4)*L.S₀ at h
  linarith only [h]

theorem gap : 2*(L.v-L.b+L.q-L.y) < L.δ - L.ε := by
  have h := L.valid.widths true 3
  rw [Data.W,coeff_sub,(L.valid.edge_terms true true).next,
    (L.valid.edge_terms true false).next, L.flat] at h
  have h' : L.i+L.k+L.n+L.o ≤ L.i₀+L.k₀+L.n₀+L.o₀ := by
    apply le_of_mul_le_mul_left _ (L.valid.top true false)
    unfold i k n o i₀ k₀ n₀ o₀
    linarith only [h]
  unfold δ ε
  linarith only [h', L.ab,L.bu,L.wy,L.yp]

end
end SPR.N9.Diagonal.Layout

