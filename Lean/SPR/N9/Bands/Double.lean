import SPR.N9.Bands.Gaps

/-!
# A directed contact in a gap contributes two roots

The endpoint signs agree and the selected row has the opposite sign.
Only the first odd gap and the last even gap use a physical end test.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands

namespace Realization

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
  {v : Bool} {k : Fin 4}

private theorem moving_choice (i : Fin 4) (v : Bool) :
    moving i (early i == v) = v := by
  unfold moving
  cases early i <;> cases v <;> rfl

theorem right_sign (F : Fence R) (he : d.extraGap false v k) :
    Signed (early k) ((side K b false v).eval (right R.ref.stable k F.y)) := by
  unfold right
  split
  · next hk =>
      let j : Fin 4 := ⟨k.val + 1,by omega⟩
      have hh := side_root R.ref false v (early j) j
      have hh' : (!early j) = early k := by rw [flip k j rfl,Bool.not_not]
      rwa [hh'] at hh
  · next hk =>
      have heq : k = 3 := by apply Fin.ext; change k.val = 3; omega
      subst k
      exact F.sign (R.high_hit (front := early 3 == v) he) v

theorem left_sign (he : d.extraGap true v k) :
    Signed (!early k) ((side K b true v).eval (left R.ref.stable k)) := by
  unfold left
  split
  · next hk =>
      let j : Fin 4 := ⟨k.val - 1,by omega⟩
      have hh := side_root R.ref true v (!early j) j
      have hh' : (!early j) = early k := (flip j k (by dsimp [j]; omega)).symm
      change Signed (!early k) ((side K b true v).eval (root R.ref.stable true (!early j) j))
      rw [← hh']
      exact hh
  · next hk =>
      have heq : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos hk)
      subst k
      exact R.at_zero (R.low_hit (front := early 0 == v) he) v

theorem even_gap_count (F : Fence R) (v : Bool) (k : Fin 4) :
    Count (side K b false v) (hi R.ref.stable false k) (right R.ref.stable k F.y)
      (2 * (d.extraGap false v k).toNat) := by
  cases he : d.extraGap false v k
  · exact Count.zero
  have hm : d.hit true k (early k == v) := he
  obtain ⟨i,h⟩ := Hit.obtain_hit hm
  obtain ⟨hl,hr⟩ := h.even_gap R F
  apply Count.two hl hr (s := early k)
  · simpa only [Bool.not_not] using! side_root R.ref false v (!early k) k
  · have hs := Hit.gap_read (odd := false) h R
    rw [moving_choice,show (!false) = true by rfl,even_gap_side] at hs
    exact hs
  · exact R.right_sign F he

theorem odd_gap_count (v : Bool) (k : Fin 4) :
    Count (side K b true v) (left R.ref.stable k) (lo R.ref.stable true k)
      (2 * (d.extraGap true v k).toNat) := by
  cases he : d.extraGap true v k
  · exact Count.zero
  have hm : d.hit false k (early k == v) := he
  obtain ⟨i,h⟩ := Hit.obtain_hit hm
  obtain ⟨hl,hr⟩ := h.odd_gap R
  apply Count.two hl hr (R.left_sign he)
  · have hs := Hit.gap_read (odd := true) h R
    rw [moving_choice,show (!true) = false by rfl,odd_gap_side] at hs
    rw [Bool.not_not]
    exact hs
  · exact side_root R.ref true v (early k) k

end Realization
end SPR.N9

