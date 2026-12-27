import SPR.N9.Triangle.Price

/-!
# Real coordinates of the two triangles

Wide means P + 2R ≤ 1. In each triangle the common edge is allowed.
The two possible values of c and of m are kept separate.
-/

noncomputable section
namespace SPR.N9.Triangle

def rate (w : Bool) (R P B : ℝ) :=
  12 / 17 * (1 + (P - R) * (1 - B) + if w then (1 - P) / 2 else 1 - R - P)

def cover (w : Bool) (R P B : ℝ) :=
  ((if w then 1 - 2 * R else P) - (P - R) * B) / (1 - R)

def loss (w : Bool) (R P : ℝ) :=
  if w then 1 - P - R else P * (1 - P) / (1 - R)

def corner (w b k : Bool) (R P B : ℝ) :=
  bill (rate w R P B) B (cover w R P B) (loss w R P)
    (if k then 1 else rate w R P B) (if b then P else R + (P - R) * B) R P

variable {W R P t x z : ℝ}

def Y (w : Bool) (W R P : ℝ) :=
  if w then (W - P - R) * (W - R) else P * (W - P)

theorem positive (w : Bool) (hr : 0 < R) (hp : R < P) (hw : P + R < W) :
    0 < (W - R) * W * W - Y w W R P * (W - P) := by
  have hp' := hr.trans hp
  have hw' := (add_pos hp' hr).trans hw
  have h₁ : P < W := by linarith only [hr,hw]
  have h₂ : P < W - R := by linarith only [hw]
  have h₃ : Y w W R P < (W - R) * W := by
    cases w
    · exact mul_lt_mul h₂ (sub_le_self W hp'.le) (sub_pos.mpr h₁) (hp'.trans h₂).le
    · unfold Y
      simp only [if_true]
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith only [hr,hp']) (hp'.trans h₂)
  exact sub_pos.mpr (mul_lt_mul h₃ (sub_le_self W hp'.le) (sub_pos.mpr h₁)
    (mul_pos (hp'.trans h₂) hw').le)

set_option maxHeartbeats 800000 in
-- Normalize the seven rational arguments of the homogeneous polynomial.
theorem raw (w b k : Bool) (hr : 0 < R) (hp : P = 1 + R) (hw : P + R < W)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hR : R = if w then z else x + z)
    (hW : W = (if w then x else x + x) + 1 + 3 * z) :
    1 ≤ corner w b k (R / W) (P / W) (t / (1 + t)) := by
  let V := 1 + t
  let N := (if w then W - R - R else P) * V - t
  let A := (12 * (W + 1) + if w then 6 * (W - P) else 12 * (W - R - P)) * V - 12 * t
  let C := R * V + if b then V else t
  let M := if k then 17 * (W * V) else A
  have ht' : 0 < V := add_pos_of_pos_of_nonneg one_pos ht
  have h₁ : R < P := by linarith only [hp]
  have h₂ : R < W := by linarith only [hw,h₁,hr]
  have hw' := hr.trans h₂
  have hd := sub_pos.mpr h₂
  have ha : 0 ≤ poly W R P t N A (Y w W R P) C M := by
    have hv := nonneg w b k hx hz ht
    norm_num only [form,lit_R,Nat.cast_ofNat,Nat.cast_one] at hv
    unfold M C A N Y V
    rw [hp,hR,hW]
    exact hv
  have hb := price hw' h₂ ht (positive w hr h₁ hw) ha
  have hA : A / (17 * (W * V)) = rate w (R / W) (P / W) (t / V) := by
    unfold rate A
    rw [hp]
    cases w <;> simp only [if_true,Bool.false_eq_true,if_false] <;> field_simp <;>
      unfold V <;> ring
  have hC : C / (W * V) = if b then P / W else R / W + (P / W - R / W) * (t / V) := by
    unfold C
    rw [hp]
    cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring
  have hN : N / ((W - R) * V) = cover w (R / W) (P / W) (t / V) := by
    unfold N cover
    rw [show 1 - R / W = (W - R) / W by field_simp,hp]
    cases w <;> simp only [if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring
  have hY : Y w W R P / ((W - R) * W) = loss w (R / W) (P / W) := by
    unfold loss Y
    rw [show 1 - R / W = (W - R) / W by field_simp]
    cases w <;> simp only [if_true,Bool.false_eq_true,if_false] <;> field_simp
  have hM : M / (17 * (W * V)) = if k then 1 else rate w (R / W) (P / W) (t / V) := by
    unfold M
    split
    · exact div_self (by positivity)
    · exact hA
  unfold corner
  change 1 ≤ bill (A / (17 * (W * V))) (t / V) (N / ((W - R) * V))
    (Y w W R P / ((W - R) * W)) (M / (17 * (W * V))) (C / (W * V)) (R / W) (P / W) at hb
  rwa [hM,hA,hC,hN,hY] at hb

end SPR.N9.Triangle
end
