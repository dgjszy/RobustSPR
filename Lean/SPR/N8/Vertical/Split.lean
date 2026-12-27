import SPR.N8.Vertical.Sheets

/-!
# Extracting the two centre contacts from the lower-even sheet
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

variable {Q : ℝ[X]} {u v : ℝ}

theorem split (hr : Early.Ray Q) (hd : Q.natDegree ≤ 8) (hp : 0 < Q.coeff 8)
    (hu : 0 < u) (ht : u < v) (zu : Q.eval u = 0) (zv : Q.eval v = 0) :
    ∃ L M : Pair, L.p ≤ M.p ∧
      ∀ t, Q.eval t = Q.coeff 8 * L.val t * M.val t * (v - t) ^ 2 * (u - t) ^ 2 := by
  obtain ⟨J,hj⟩ := Head.extract hr hd hu ht zu zv
  obtain ⟨L,M,h⟩ := Twin.split hj.degree (hj.top.trans_gt hp) hj.ray
  have hf (t) : Q.eval t = Q.coeff 8*L.val t*M.val t*(v-t)^2*(u-t)^2 := by
    rw [hj.factor,h,hj.top]
  rcases le_total L.p M.p with hm|hm
  · exact ⟨L,M,hm,hf⟩
  · exact ⟨M,L,hm,fun t => by rw [hf,mul_right_comm (Q.coeff 8)]⟩

end
end SPR.N8.Vertical
