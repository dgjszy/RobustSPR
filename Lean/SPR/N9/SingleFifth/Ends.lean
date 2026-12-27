import SPR.N9.SingleFifth.Price
import SPR.N9.SingleScale.Last

/-!
# Two true bounds on the terminal factor

With Z = 1 − x / δ and M = 1 − x / ν, the second bound is
βν / δ = β(1 − Z) / (1 − M). All three distances are in the same unit.
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)

def firstBid := t.u + t.rebate
def lastBid := t.β * (1 - t.Z) / (1 - t.M)

theorem first_pos : 0 < t.firstBid := add_pos (one_pos.trans t.up) t.rebate_pos
theorem last_pos : 0 < t.lastBid :=
  div_pos (mul_pos t.βp (sub_pos.mpr t.Z1)) (sub_pos.mpr t.M1)

theorem last_form : t.lastBid = t.β * t.ν / t.δ := by
  have he : 1 - t.M = t.x / t.ν := by
    have hn := t.np
    rw [M]
    field_simp
    ring
  have hx := t.xp
  have hn := t.np
  have hd := t.δp
  rw [lastBid,z_minus,he]
  field_simp

end SPR.N9.SingleScale.Layout

namespace SPR.N9.SingleFifth
open Twelve SPR.N8 SingleScale
variable (C : Pole44.Chart) (hs : C.row = 6) (L : Twin.Pair)

theorem theta : C.oddScale ≤ 1 := by
  let A := C.ok.physical false
  change A.p / A.g ≤ 1
  rw [div_le_one A.gp,← sub_nonneg,A.top_eq]
  exact A.width.coeff 4

theorem late_eq :
    late (C.realFifth hs L) / (C.w - C.τ) =
      (readout C).β * (readout C).ν / (C.oddScale * rel C C.N) := by
  change (C.β - C.τ) * (C.ν - C.τ) / (C.oddScale * (C.N - C.τ)) / (C.w - C.τ) =
    rel C C.β * rel C C.ν / (C.oddScale * rel C C.N)
  have hh := C.oddScale_pos
  have hw := sub_pos.mpr C.τw
  have hn := sub_pos.mpr (C.τw.trans C.wN)
  unfold rel
  field_simp

theorem bids :
    let t := readout C
    max t.firstBid t.lastBid < late (C.realFifth hs L) / (C.w - C.τ) := by
  let t := readout C
  have hn : 0 < rel C C.N := (first C).symm.trans_lt (rel_mono C (C.τw.trans C.wN))
  have hu := mul_pos C.oddScale_pos hn
  have hv : C.oddScale * rel C C.N < t.δ :=
    (mul_le_of_le_one_left hn.le (theta C)).trans_lt (rel_mono C C.Nδ)
  dsimp only
  rw [late_eq,max_lt_iff,t.last_form]
  exact ⟨(lt_div_iff₀ hu).mpr (SingleChord.opening C hs L),
    div_lt_div_of_pos_left (mul_pos t.βp t.np) hu hv⟩

end SPR.N9.SingleFifth
end
