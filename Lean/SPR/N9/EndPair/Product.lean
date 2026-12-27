import SPR.N9.EndPair.Normalize
import SPR.N9.EndPair.Joint

/-!
# The extremal reading and the fifth contact constrain the same poles
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open Pencil

/-- The fifth contact at the original gain controls the two remaining roots. -/
theorem coupled [Trail (route C.late)] : (C.h-C.d)*(C.Y-C.d) < C.d*(C.d-C.i) := by
  obtain ⟨k,hk,he,_⟩ := Middle.attain C.M
  have hd := Descent.drop C.M
  have hx : C.x k < C.f :=
    (inv_lt_inv₀ (C.tp k (by omega)) (C.tp 5 (by decide))).mpr (C.M.strict (by omega))
  rw [he,C.price_form (row C.M k hk) hx.le,
    C.price_form (Descent.fifthRow C.M) le_rfl] at hd
  change C.scale * C.free (C.x k) / C.pair (C.x k) <
    C.scale * C.free C.f / C.pair C.f at hd
  have hl := hd.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (C.free_fall hx) C.scale_pos.le) (C.pair_pos le_rfl).le)
  exact Contraction.product (C.xp k (by omega)) hx C.fd (C.iK.trans C.Kf)
    ((div_lt_div_iff_of_pos_left (mul_pos C.scale_pos (C.free_pos hx.le))
      (C.pair_pos hx.le) (C.pair_pos le_rfl)).mp hl)

theorem pay {m : ℝ} (hm : m < C.Y) (hr : m*(m-C.i) = (C.Y-m)^2) :
    m ≤ C.g ∨ C.h + m ≤ C.g + C.L := by
  have hi := C.zp false false 1 (by decide)
  have hf := C.iK.trans C.Kf
  have gh := C.gB.trans C.Bh
  have pay : m ≤ C.g ∨ C.h + m ≤ C.g + C.Y := by
    by_cases he : C.late = .old
    · letI : Trail (route C.late) := by rw [he]; exact inferInstanceAs (Trail word)
      exact Contraction.split hi (hf.trans C.fd) C.dg.le gh hm hr C.coupled
    have hc : (C.Y-C.g)*(C.q-C.g) ≤ C.g*(C.g-C.f) := C.ceiling he
    have hq := C.hL.trans (C.Lw.trans (C.wj.trans (C.jp.trans C.pq)))
    have ig := hf.trans (C.fd.trans C.dg)
    apply Contraction.split hi ig le_rfl gh hm hr
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hq _)
      (sub_pos.mpr (C.gB.trans C.BY))).trans_le (hc.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hf.le _) (hi.trans ig).le))
  exact pay.imp_right fun h' => h'.trans (add_le_add_right (C.Yγ.trans C.γL).le _)

end Chart

end
end SPR.N9.EndPair
