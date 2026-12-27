import SPR.N9.Crest.Positive

/-!
# Interpret the two bounds and the angular remainder on actual coordinates
-/
namespace SPR.N9.Crest
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet
variable {p q b y : ℝ}

theorem nonneg {i : ℕ} (hi : check i = true) (hp : 0 < p) (hq : p < q)
    (hy : LowJet.Unit y) :
    0 ≤ value (pt p (q - p) y 0 0 0) (cell i) := by
  have he : On 2 (cell i) := closer (fun x hx _ => Radix.sound hi x hx)
  apply he
  · intro j
    match j with
    | 0 => exact hp.le
    | 1 => exact (sub_pos.mpr hq).le
    | 2 => exact hy.1
    | 3 | 4 | 5 | _ + 6 => exact le_rfl
  intro j hj
  match j with
  | 0 | 1 => omega
  | 2 => exact hy.2
  | 3 | 4 | 5 | _ + 6 => exact zero_le_one

theorem common (p q b y : ℝ) (j : ℕ) (h : j ≠ 2) :
    pt p (q - p) y 0 0 0 j = pt p (q - p) b 0 0 0 j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (h rfl)

theorem first (hp : 0 < p) (hq : p < q) (hb : 0 < b) (hc : b ≤ 1 / 2) :
    0 ≤ budget false p q b := by
  have ht := nonneg left hp hq (y := 2 * b) ⟨by positivity,by linarith only [hc]⟩
  have hv : 0 ≤ value (pt p (q - p) b 0 0 0) (start 0) := by
    simp only [cell,show ¬(0 = 2) by decide,show ¬(0 = 1) by decide,↓reduceIte] at ht
    refine pull ht ?_ ?_ (common _ _ _ _)
    · norm_num [N,value]
    · norm_num [N,value,pt]; ring
  have hw : 0 ≤ budget false p (p + (q - p)) b := hv
  rwa [add_sub_cancel] at hw

theorem second (hp : 0 < p) (hq : p < q) (hb : 1 / 2 ≤ b) (hc : b < 1) :
    0 ≤ budget true p q b := by
  have ht := nonneg right hp hq (y := 2 * b - 1) ⟨by linarith only [hb],by linarith only [hc]⟩
  have hv : 0 ≤ value (pt p (q - p) b 0 0 0) (start 1) := by
    simp only [cell,show ¬(1 = 2) by decide,↓reduceIte] at ht
    refine pull ht ?_ ?_ (common _ _ _ _)
    · norm_num [N,value]
    · norm_num [N,value,pt]; ring
  have hw : 0 ≤ budget true p (p + (q - p)) b := hv
  rwa [add_sub_cancel] at hw

theorem third (hp : 0 < p) (hq : p < q) (hc : b ≤ 1 / 2)
    (hr : q - p < (1 + 2 * q + p * q) * b) : 0 ≤ triangle p q b := by
  let J := 1 + 2 * q + p * q
  have hd : 0 < J - 2 * (q - p) := by dsimp [J]; nlinarith only [hp,mul_pos hp (hp.trans hq)]
  let u := (2 * J * b - 2 * (q - p)) / (J - 2 * (q - p))
  have hJ : 0 < J := by have := hp.trans hq; unfold J; positivity
  have hu : LowJet.Unit u := by
    unfold u
    refine ⟨div_nonneg ?_ hd.le,(div_le_one hd).mpr ?_⟩
    · unfold J
      linarith only [hr]
    linarith only [mul_le_mul_of_nonneg_left hc hJ.le]
  have ht := nonneg lower hp hq hu
  have hv : 0 ≤ value (pt p (q - p) b 0 0 0) (start 2) := by
    simp only [cell,↓reduceIte] at ht
    refine pull ht ?_ ?_ (common _ _ _ _)
    · norm_num [N,value,pt]
      unfold J at hJ
      linarith only [hJ]
    · have sub (x y : Expr) : value (pt p (q - p) u 0 0 0) (x - y) =
          value (pt p (q - p) u 0 0 0) x - value (pt p (q - p) u 0 0 0) y := rfl
      norm_num [N,value,pt,sub]
      have he : (J - 2 * (q - p)) * u = 2 * J * b - 2 * (q - p) :=
        mul_div_cancel₀ _ hd.ne'
      unfold J at he
      linarith only [he]
  have hw : 0 ≤ triangle p (p + (q - p)) b := hv
  rwa [add_sub_cancel] at hw

end
end SPR.N9.Crest
