import SPR.N8.Radius.Read

/-!
# Curvature comparison for m = 4 at small final distance
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open Lean.Grind.CommRing Slope.Test Slope.Mixed

private theorem early4_0 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 4+x
    let e := N 0+N 4*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₀ 4 5 a e + N 4 * c₁ 4 5 a e := by
  let a : Expr := N 4+.var 3
  let e : Expr := N 0+N 4*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₀ 4 5 a e+N 4*c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

private theorem early4_1 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 4+x
    let e := N 4+N 4*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₀ 4 5 a e + N 4 * c₁ 4 5 a e := by
  let a : Expr := N 4+.var 3
  let e : Expr := N 4+N 4*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₀ 4 5 a e+N 4*c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

private theorem early4_2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 4+x
    let e := N 8+N 4*y
    0 ≤ c₀ 4 5 a e ∧
    0 ≤ c₀ 4 5 a e + N 4 * c₁ 4 5 a e := by
  let a : Expr := N 4+.var 3
  let e : Expr := N 8+N 4*.var 0
  exact ⟨sound (e := c₀ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₀ 4 5 a e+N 4*c₁ 4 5 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

theorem early {a e L : ℝ} (ha : 4 ≤ a) (h0 : 0 ≤ e) (he : e < 12)
    (hp : 0 ≤ L) (hl : L ≤ 4) :
    0 ≤ c₀ 4 5 a e + L * c₁ 4 5 a e := by
  obtain ⟨x,hx,ha'⟩ := exists_nonneg_add_of_le ha
  have h12 := he
  rcases lt_or_ge e 4 with h4|h4
  · obtain ⟨y,hy,hy',hy''⟩ := split h0 h4
    have h := early4_0 hx hy hy'
    dsimp only at h
    norm_num [N] at h hy''
    rw [ha',← hy''] at h
    linarith only [mul_nonneg h.1 (sub_nonneg.mpr hl),mul_nonneg hp h.2]
  rcases lt_or_ge e 8 with h8|h8
  · obtain ⟨y,hy,hy',hy''⟩ := split h4 h8
    have h := early4_1 hx hy hy'
    dsimp only at h
    norm_num [N] at h hy''
    rw [ha',← hy''] at h
    linarith only [mul_nonneg h.1 (sub_nonneg.mpr hl),mul_nonneg hp h.2]
  obtain ⟨y,hy,hy',hy''⟩ := split h8 h12
  have h := early4_2 hx hy hy'
  dsimp only at h
  norm_num [N] at h hy''
  rw [ha',← hy''] at h
  linarith only [mul_nonneg h.1 (sub_nonneg.mpr hl),mul_nonneg hp h.2]

end
end SPR.N8.Radius
