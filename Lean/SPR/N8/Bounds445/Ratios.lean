import SPR.N8.Bounds445.Open
import SPR.N8.Dyadic.Cross

/-!
# Products, quotients and saturated endpoints
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic


variable {x y z : ℝ} {a b c : ℕ}

theorem lowerQ (hz : 0 ≤ z) (he : val a ≤ z * val b) : Lo (quot a b) z := by
  by_cases hb : b = 0
  · rw [hb, quot, Nat.div_zero]
    exact Lo.zero hz
  exact le_of_mul_le_mul_right ((floor_div a b).trans he)
    (vzero.symm.trans_lt (vlt.mpr (Nat.pos_of_ne_zero hb)))

theorem lower (h : Lo a x) (k : Hi b y) (hz : 0 ≤ z) (he : x ≤ z * y) :
    Lo (quot a b) z :=
  lowerQ hz (h.le.trans (he.trans (mul_le_mul_of_nonneg_left k.le hz)))

theorem upperQ (hz : Hi c z) (he : z * val b ≤ val a) : Hi (bound a b c) z := by
  unfold bound
  split
  · exact hz
  · rename_i hn
    have hp : 0 < b := Nat.pos_of_ne_zero (by simpa using hn)
    exact hz.best ⟨hz.nn, le_of_mul_le_mul_right (he.trans (ceil_div _ hp))
      (vzero.symm.trans_lt (vlt.mpr hp))⟩

theorem upper (h : Hi a x) (k : Lo b y) (hz : Hi c z) (he : z * y ≤ x) :
    Hi (bound a b c) z :=
  upperQ hz ((mul_le_mul_of_nonneg_left k.le hz.nn).trans (he.trans h.le))

theorem capQ (hz : 0 ≤ z) (hu : z ≤ 1) (he : z * val b ≤ val a) :
    Hi (cap a b) z :=
  (Hi.self a).cross (Lo.self b) hz hu he

theorem cutLo (h : Lo a x) (k : Hi b y) (hz : 0 ≤ z) (he : x - y ≤ z) :
    Lo (a - b) z := by
  rcases le_total a b with hab|hab
  · rw [Nat.sub_eq_zero_of_le hab]
    exact Lo.zero hz
  · unfold Lo
    rw [vsub hab]
    exact (sub_le_sub h.le k.le).trans he

theorem cutHi (h : Hi a x) (k : Lo b y) (hz : 0 ≤ z) (he : z ≤ x - y) :
    Hi (a - b) z := (h.sub k (sub_nonneg.mp (hz.trans he))).to hz he

theorem plusOne (a : ℕ) : val a / 2 ≤ val (a / 2 + 1) := by
  have hh : a ≤ 2 * (a / 2 + 1) := by omega
  have hl := vle.mpr hh
  rw [vmul, Nat.cast_ofNat] at hl
  linarith

theorem halfHi (h : Hi a x) : Hi (a / 2 + 1) (x / 2) :=
  ⟨div_nonneg h.nn (by norm_num), (div_le_div_of_nonneg_right h.le (by norm_num)).trans
    (plusOne a)⟩

theorem mixLo (h : Lo a x) (k : Lo b y) (hx : x ≤ 1) (hy : y ≤ 1) :
    Lo (mixL a b) (x + (1 - x) * y) := by
  have hh := (h.comp hx).mul (k.comp hy)
  apply cutLo Lo.one hh (add_nonneg h.nn (mul_nonneg (sub_nonneg.mpr hx) k.nn))
  exact le_of_eq (by ring)

theorem mixHi (h : Hi a x) (k : Hi b y) (hx : x ≤ 1) (hy : y ≤ 1) :
    Hi (mixH a b) (x + (1 - x) * y) := by
  have hh := (h.comp hx).mul (k.comp hy)
  apply cutHi Hi.one hh (add_nonneg h.nn (mul_nonneg (sub_nonneg.mpr hx) k.nn))
  exact le_of_eq (by ring)

theorem mixH_one (a b : ℕ) : val (mixH a b) ≤ 1 := oneMinus _

end
end SPR.N8.Bounds445
