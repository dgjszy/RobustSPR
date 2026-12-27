import SPR.N8.Radius.Read

/-!
# Curvature comparison for m = 4
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open Lean.Grind.CommRing Slope.Test Slope.Mixed

private theorem test4_0 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 5+x
    let e := N 0+N 2*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₁ 4 5 a e := by
  let a : Expr := N 5+.var 3
  let e : Expr := N 0+N 2*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

private theorem test4_1 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 5+x
    let e := N 2+N 2*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₀ 4 5 a e + N 12 * c₁ 4 5 a e ∧
    0 ≤ leftTest 4 5 a e ∧
    0 ≤ rightTest 4 5 a e := by
  let a : Expr := N 5+.var 3
  let e : Expr := N 2+N 2*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₀ 4 5 a e+N 12*c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := leftTest 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := rightTest 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

private theorem test4_2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 5+x
    let e := N 4+N 2*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₀ 4 5 a e + N 12 * c₁ 4 5 a e ∧
    0 ≤ leftTest 4 5 a e ∧
    0 ≤ rightTest 4 5 a e := by
  let a : Expr := N 5+.var 3
  let e : Expr := N 4+N 2*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₀ 4 5 a e+N 12*c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := leftTest 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := rightTest 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

private theorem test4_3 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 5+x
    let e := N 6+N 1*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₀ 4 5 a e + N 12 * c₁ 4 5 a e ∧
    0 ≤ leftTest 4 5 a e ∧
    0 ≤ rightTest 4 5 a e := by
  let a : Expr := N 5+.var 3
  let e : Expr := N 6+N 1*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₀ 4 5 a e+N 12*c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := leftTest 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := rightTest 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

private theorem test4_4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 5+x
    let e := N 7+N 5*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₀ 4 5 a e + N 12 * c₁ 4 5 a e ∧
    0 ≤ leftTest 4 5 a e ∧
    0 ≤ N 0 - a₀ a e := by
  let a : Expr := N 5+.var 3
  let e : Expr := N 7+N 5*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₀ 4 5 a e+N 12*c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := leftTest 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := N 0-a₀ a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

theorem payment4 {a e L : ℝ} (ha : 5 ≤ a) (h0 : 0 ≤ e) (he : e < 12)
    (hp : 0 ≤ L) (hb : 0 < b₁ a e)
    (hh : 12 < L → b₁ a e * L < upper a e ∨ N 12 * b₁ a e * L < atThree a e) :
    0 ≤ c₀ 4 5 a e + L * c₁ 4 5 a e := by
  obtain ⟨x,hx,ha'⟩ := exists_nonneg_add_of_le ha
  have h12 := he
  rcases lt_or_ge e 2 with h2|h2
  · obtain ⟨y,hy,hy',hy''⟩ := split h0 h2
    have h := test4_0 hx hy hy'
    dsimp only at h
    norm_num [N] at h hy''
    rw [ha',← hy''] at h
    exact add_nonneg h.1 (mul_nonneg hp h.2)
  rcases lt_or_ge e 4 with h4|h4
  · obtain ⟨y,hy,hy',hy''⟩ := split h2 h4
    have h := test4_1 hx hy hy'
    dsimp only at h
    norm_num [N] at h hy''
    rw [ha',← hy''] at h
    rcases le_or_gt L 12 with hs|hs
    · linarith only [mul_nonneg h.1 (sub_nonneg.mpr hs),mul_nonneg hp h.2.1]
    · exact pay (by linarith only [ha]) h0 hb hs (hh hs) _ _ h.1 h.2.2.1
        (.inl h.2.2.2)
  rcases lt_or_ge e 6 with h6|h6
  · obtain ⟨y,hy,hy',hy''⟩ := split h4 h6
    have h := test4_2 hx hy hy'
    dsimp only at h
    norm_num [N] at h hy''
    rw [ha',← hy''] at h
    rcases le_or_gt L 12 with hs|hs
    · linarith only [mul_nonneg h.1 (sub_nonneg.mpr hs),mul_nonneg hp h.2.1]
    · exact pay (by linarith only [ha]) h0 hb hs (hh hs) _ _ h.1 h.2.2.1
        (.inl h.2.2.2)
  rcases lt_or_ge e 7 with h7|h7
  · obtain ⟨y,hy,hy',hy''⟩ := split h6 h7
    have h := test4_3 hx hy hy'
    dsimp only at h
    norm_num [N] at h hy''
    rw [ha',← hy''] at h
    rcases le_or_gt L 12 with hs|hs
    · linarith only [mul_nonneg h.1 (sub_nonneg.mpr hs),mul_nonneg hp h.2.1]
    · exact pay (by linarith only [ha]) h0 hb hs (hh hs) _ _ h.1 h.2.2.1
        (.inl h.2.2.2)
  obtain ⟨y,hy,hy',hy''⟩ := split h7 h12
  have h := test4_4 hx hy hy'
  dsimp only at h
  norm_num [N] at h hy''
  rw [ha',← hy''] at h
  rcases le_or_gt L 12 with hs|hs
  · linarith only [mul_nonneg h.1 (sub_nonneg.mpr hs),mul_nonneg hp h.2.1]
  · exact pay (by linarith only [ha]) h0 hb hs (hh hs) _ _ h.1 h.2.2.1
      (.inr h.2.2.2)

end
end SPR.N8.Radius
