import SPR.N9.PeakCone.Odd

/-!
# Only indices strictly above one plus the excess can help
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Peak
variable (P : Peak)

theorem tiny {i : Fin 5} (hi : (m i : ℝ) ≤ P.e) : P.V i ≤ 0 ∧ P.D i ≤ 0 := by
  have hn : (0:ℝ) ≤ m i := by positivity
  have h : (m i:ℝ)+1-2*(P.a+P.e) ≤ 0 := by linarith [P.a1]
  constructor
  · refine (P.upper i).trans ?_
    linarith only [mul_nonpos_of_nonneg_of_nonpos hn h,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) P.k0]
  · unfold D p; linarith [P.k1]

theorem term {i : Fin 5} (hi : P.e < m i) :
    P.V i ≤ bend (m i) P.a P.e ∧ P.D i ≤ slope (m i) P.e := by
  have h : 0 < m i := by exact_mod_cast (P.ep.trans hi)
  have hm : m i = 1 ∨ m i = 2 ∨ m i = 3 ∨ m i = 4 := by unfold m at *; omega
  have hu := (P.upper i).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left P.k1 (sub_nonneg.mpr hi.le)))
  unfold D p
  rcases hm with h|h|h|h <;> rw [h] at hu ⊢ <;>
    norm_num [bend,slope,N] at hu ⊢ <;> constructor <;> linarith [P.k1]

theorem active {i : Fin 5} {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ P.l)
    (ht : 0 < P.T i x) :
    P.live (m i) ∧ P.T i x ≤ total (m i) P.a P.e P.l := by
  have hi : P.e < m i := by
    by_contra! h
    have hv := P.tiny h
    exact ht.not_ge (add_nonpos hv.1 (mul_nonpos_of_nonneg_of_nonpos hx hv.2))
  obtain ⟨hv,hd⟩ := P.term hi
  have hh := ht.trans_le (add_le_add hv (mul_le_mul_of_nonneg_left hd hx))
  have hm : m i = 1 ∨ m i = 2 ∨ m i = 3 ∨ m i = 4 := by
    have : 0 < m i := by exact_mod_cast (P.ep.trans hi)
    unfold m at *; omega
  have hp : 0 < slope (m i) P.e := by
    by_contra! h
    have ht' : 0 < bend (m i) P.a P.e := by
      linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hx h]
    rcases hm with hh|hh|hh|hh <;> rw [hh] at ht' hi h <;>
      norm_num [slope,bend,N] at ht' hi h <;>
      nlinarith [P.ep,P.a1]
  refine ⟨⟨hm.resolve_left ?_,hp⟩,add_le_add hv ?_⟩
  · intro h
    rw [h] at hp
    norm_num [slope,N] at hp
    linarith [P.ep]
  · exact (mul_le_mul_of_nonneg_left hd hx).trans (mul_le_mul_of_nonneg_right hu hp.le)

end Peak

end
end SPR.N9.PeakCone
