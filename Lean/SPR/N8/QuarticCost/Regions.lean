import SPR.N8.QuarticCost.Row00
import SPR.N8.QuarticCost.Row01
import SPR.N8.QuarticCost.Row10
import SPR.N8.QuarticCost.Row11
import SPR.N8.QuarticCost.Row20
import SPR.N8.QuarticCost.Row21
import SPR.N8.QuarticCost.Row30
import SPR.N8.QuarticCost.Row31
import SPR.N8.Triple.Cost
import SPR.N8.QuarticCost.Interpolate

/-!
# All four parameter domains, including their common boundaries
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

variable {a M O z : ℝ}

theorem near (ha : 1 / 16 ≤ a) (hm : (3 + 7 * a) / 4 ≤ M)
    (ho : 0 < O) (ho' : O < M) (hz : 1 - a ^ 2 ≤ z) (hz' : z ≤ 1)
    (hu : (a + 2) / (M + 2) ≤ z) (hc : z * O ≤ 2 * a + 4 * a ^ 2) :
    Check a (7 / 5 * (1 + a) - 1) M O z (7 / 5) 2 (1 + z) := by
  obtain ⟨y,hy,hey⟩ := exists_nonneg_add_of_le hm
  rcases lt_or_ge a (1/3) with h|h
  · have hi : O < 15/4*a := by
      have hh : 0 < a := by linarith only [ha]
      have he : (2*a+4*a^2) < (1-a^2)*(15/4*a) := by
        linarith only [mul_pos (mul_pos hh (sub_pos.mpr h))
          (show 0 < 21+15*a by positivity)]
      apply lt_of_mul_lt_mul_left _ (by nlinarith only [h,hh] : 0 ≤ 1-a^2)
      exact ((mul_le_mul_of_nonneg_right hz ho.le).trans hc).trans_lt he
    obtain ⟨x,hx,hex⟩ := compact ha h
    obtain ⟨u,hu,heu⟩ := compact ho.le hi
    rw [zero_add] at heu
    have hh := interpolate (a := a) (J := 7/5*(1+a)-1) (M := M) (O := O)
      (f := 7/5) (k := 2) 1 hz hz'
    simp only [one_mul] at hh
    apply hh <;> rw [heu,← hey,hex]
    · exact row00 hx hy hu
    · exact row01 hx hy hu
  obtain ⟨u,hp,heu⟩ := compact ho.le ho'
  rw [zero_add] at heu
  rcases lt_or_ge a (1/2) with he|he
  · obtain ⟨x,hx,hex⟩ := compact h he
    have hh := interpolate (a := a) (J := 7/5*(1+a)-1) (M := M) (O := O)
      (f := 7/5) (k := 2) 1 hz hz'
    simp only [one_mul] at hh
    apply hh <;> rw [heu,← hey,hex]
    · exact row10 hx hy hp
    · exact row11 hx hy hp
  obtain ⟨x,hx,hex⟩ := exists_nonneg_add_of_le he
  have hh := interpolate (a := a) (J := 7/5*(1+a)-1) (M := M) (O := O)
    (f := 7/5) (k := 2) 1 hu hz'
  simp only [one_mul] at hh
  apply hh <;> rw [heu,← hey,← hex]
  · exact row20 hx hy hp
  · exact row21 hx hy hp

theorem distant (ha : 7 / 10 ≤ a) (hm : 2 * a + 2 ≤ M) (ho : 0 < O) (ho' : O < M)
    (hu : (a + 2) / (M + 2) ≤ z) (hz : z ≤ 1 / 2) : Check a a M O z 1 1 1 := by
  obtain ⟨x,hx,hex⟩ := exists_nonneg_add_of_le ha
  obtain ⟨y,hy,hey⟩ := exists_nonneg_add_of_le hm
  obtain ⟨u,hp,heu⟩ := compact ho.le ho'
  rw [zero_add] at heu
  have hh := interpolate (a := a) (J := a) (M := M) (O := O) (f := 1) (k := 1) 0 hu hz
  simp only [zero_mul,add_zero] at hh
  apply hh <;> rw [heu,← hey,← hex]
  · exact row30 hx hy hp
  · exact row31 hx hy hp

end
end SPR.N8.QuarticCost
