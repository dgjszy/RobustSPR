import SPR.N9.Crown.Read

/-!
# Exact top coefficients and the cost of the fifth degree
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable {m : ℕ} (L : Layout m)


open Quintic SPR.General.RadiusBound

def extra := (L.i-L.u)+(L.k-L.v)+(L.d-L.v)+(L.n-L.γ)+(L.z-L.u)+(L.o-L.c)

theorem extra_pos : 0 < L.extra := by
  have hi := L.ui
  have hk := L.vk
  have hd := L.vd
  have hn := L.γn
  have hz := L.uv.trans (L.vγ.trans (L.γj.trans (L.jζ.trans L.ζz)))
  have ho := L.co
  unfold extra
  positivity

theorem spectrum :
    Terms L.Q 8 L.q (L.A - L.q*(L.c+L.d+L.j+L.z+L.i+L.k+L.n+L.o)) := by
  have hA := Terms.lower (natDegree_mul_le.trans
    (Nat.add_le_add (L.valid.deg false) (L.valid.edge false true)))
  rw [coeff_mul_add_eq_of_natDegree_le (L.valid.deg false) (L.valid.edge false true)] at hA
  have hf := Shift.factor (L.valid.z_order true true).injective (L.valid.edge true true)
    (L.valid.root true true)
  rw [nodeProduct,Fin.prod_univ_four] at hf
  have ht := ((((((L.valid.weak_terms true).times L.i).times L.k).times L.n).times L.o).times
    0).scale (L.H.coeff 4)
  have h₀ := hA.plus ht
  change Terms _ 8 _ _ at h₀
  have hs : Terms L.Q 8 L.q (L.A - L.q*(L.c+L.d+L.j+L.z+L.i+L.k+L.n+L.o)) := by
    unfold Q Data.Q q A c d j z i k n o H F
    simp only [i,k,n,o,H] at h₀
    rw [show X * L.D.P true * L.D.A true true =
        C ((L.D.A true true).coeff 4) *
          (L.D.P true * (X - C L.i) * (X - C L.k) * (X - C L.n) * (X - C L.o) * (X-C 0)) by
      conv => lhs; rw [hf]
      simp only [i,k,n,o,map_zero,sub_zero]
      ring]
    simp only [i,k,n,o]
    convert h₀ using 1
    · ring
    norm_num [level]
    ring
  exact hs

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem coefficients :
    p.coeff 5 = L.q ∧ p.coeff 4 + L.q * (2 * L.c + L.γ + L.j) + L.q * L.extra = L.A := by
  have hp : Terms p 4 (p.coeff 5) (p.coeff 4) := ⟨h.sheet.degree,rfl,rfl⟩
  have hq := (((hp.times L.u).times L.v).times L.u).times L.v
  rw [show p*(X-C L.u)*(X-C L.v)*(X-C L.u)*(X-C L.v) = L.Q by rw [h.factor]; ring] at hq
  have he : p.coeff 5 = L.q := hq.top.symm.trans L.spectrum.top
  refine ⟨he,?_⟩
  have hs := hq.next.symm.trans L.spectrum.next
  rw [he] at hs
  unfold extra
  linarith only [hs]

theorem cost : p.coeff 4 + L.q * (2 * L.c + L.γ + L.j) ≤ L.A := by
  rw [← h.coefficients.2]
  exact le_add_of_nonneg_right (mul_pos L.q_pos L.extra_pos).le

end Residual


end
end SPR.N9.Crown.Layout



