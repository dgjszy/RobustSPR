import SPR.N9.RightPair.Odd

/-!
# The first pole after removing the affine part
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial SecPair PairWidth

namespace Odd

variable (P : Span) (D : ℝ[X]) (K i : ℝ)

def surplus := part P D K - P.shift i

theorem split (hi : i < P.p) :
    paid P D K i = 1 + surplus P D K i * (P.shift i)⁻¹ := by
  rw [paid,surplus,sub_mul,P.inverse hi,add_sub_cancel]

theorem down (hc : PositiveCoeffs D) (hd : D.natDegree ≤ 4)
    (ht : D.coeff 4 = 1) (hk : 0 < K) (hp : K < P.p) (hi : 0 ≤ i) :
    Down (surplus P D K i) := by
  have h := remainder P D K hc hd ht hk hp
  rw [surplus,Span.shift,sub_sub_eq_add_sub,add_sub_right_comm]
  exact ⟨fun b => add_pos_of_pos_of_nonneg (h.pos b) hi,add_le_add_left h.falls _,
    fun b => add_nonpos (h.slope b) le_rfl⟩

theorem true_value (hp : 0 < P.p) (hk : K < P.p) (hi : i < P.p) :
    val (paid P D K i) true = D.eval P.q/(P.q^2*(P.q-K)*(P.q-i)) := by
  simp only [paid,part,val_mul,SecPair.val_pow,val_inv,Span.val_X,Span.val_shift,
    (reads P true D).1,Span.high]
  have a := hp.trans P.lt
  have b := sub_pos.mpr (hk.trans P.lt)
  have c := sub_pos.mpr (hi.trans P.lt)
  field_simp

end Odd

end
end SPR.N9.RightPair
