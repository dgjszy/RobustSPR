import SPR.N9.WindowProof.Checks

/-!
# Passing the three tests at rounded bounds

Neither the lower pole estimate nor the lower estimate of the last
denominator is used as a divisor. Both may vanish.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

theorem real_upper (h : Laws v) {a d : ℕ} (ha : val a ≤ v.pair)
    (hd : val d ≤ den v) :
    ask v * val a * val d ≤ (v.d + v.y) * (v.W * val a + v.S * (1 - v.t) * val d) := by
  have h₁ : v.W / den v * val d ≤ v.W :=
    (mul_le_mul_of_nonneg_left hd (div_pos v.Wp (den_pos v)).le).trans_eq
      (div_mul_cancel₀ _ (den_pos v).ne')
  have h₂ : v.S * (1 - v.t) / v.pair * val a ≤ v.S * (1 - v.t) :=
    (mul_le_mul_of_nonneg_left ha
      (div_nonneg (mul_nonneg v.Sp (sub_pos.mpr v.tu).le) v.pairp.le)).trans_eq
      (div_mul_cancel₀ _ v.pairp.ne')
  have he := add_le_add (mul_le_mul_of_nonneg_right h₁ (nn a))
    (mul_le_mul_of_nonneg_right h₂ (nn d))
  linarith only [mul_le_mul_of_nonneg_right (last_test h) (mul_nonneg (nn a) (nn d)),
    mul_le_mul_of_nonneg_left he (add_pos v.dp v.yp).le]

theorem first_ok (f : Ready c v) (h : Laws v) (hl : Lower l v)
    {a : ℕ} (ha : val a ≤ ask v) :
    Nat.ble (mulD (a - scale) (scale - mulU c.X l.c)) (mulU c.Y l.W) = true := by
  have hc := prod_upper f.X hl.cMax v.cp.le
  rw [mul_comm v.x] at hc
  have hd := diff_lower unit.le hc v.cx.le
  apply fit _ (prod_upper f.Y hl.W v.Wp.le)
  apply (mul_lower _ _).trans
  rw [sub,unit]
  rcases le_total (val a) 1 with he|he
  · rw [max_eq_left (sub_nonpos.mpr he),zero_mul]
    exact (mul_pos v.yp v.Wp).le
  rw [max_eq_right (sub_nonneg.mpr he)]
  exact (mul_le_mul (sub_le_sub_right ha _) hd (nn _)
    (sub_nonneg.mpr (he.trans ha))).trans (first_test h)

theorem second_ok (f : Ready c v) (h : Laws v) {a T : ℕ} (ha : val a ≤ ask v)
    (ht : v.t ≤ val T) :
    Nat.ble (mulD a c.d) (mulU T (c.d + c.Y)) = true := by
  have he : ask v * val c.d ≤ v.t * (val c.d + v.y) := by
    apply le_of_mul_le_mul_right _ v.dp
    linarith only [mul_le_mul_of_nonneg_right (weak_ask h) (nn c.d),
      mul_le_mul_of_nonneg_left f.d (mul_pos v.tp v.yp).le]
  apply fit ((prod_lower ha (le_refl (val c.d))).trans he)
  exact prod_upper ht (addU le_rfl f.Y) (add_pos_of_nonneg_of_pos (nn _) v.yp).le

theorem last_ok (f : Ready c v) (h : Laws v) (hu : Higher u v) (hl : Lower l v)
    {a q d : ℕ} (hq : val q ≤ ask v) (ha : val a ≤ v.pair) (hd : val d ≤ den v) :
    Nat.ble (mulD (mulD q a) d) (mulU (c.D + c.Y)
      (mulU l.W a + mulU (mulU (saving c u l) (scale - l.t)) d)) = true := by
  have hs := prod_upper (save_upper f hu hl) (diff_upper unit.ge hl.t)
    (sub_pos.mpr v.tu).le
  have he := addU (prod_upper hl.W (le_refl (val a)) (nn a))
    (prod_upper hs (le_refl (val d)) (nn d))
  have hn := add_nonneg (mul_nonneg v.Wp.le (nn a))
    (mul_nonneg (mul_nonneg v.Sp (sub_pos.mpr v.tu).le) (nn d))
  exact fit ((prod_lower (prod_lower hq le_rfl) le_rfl).trans (real_upper h ha hd))
    (prod_upper (addU f.D f.Y) he hn)

theorem costs (f : Ready c v) (h : Laws v) (hu : Higher u v) (hl : Lower l v)
    (w : Valid s v) : costChecks c u l s = true := by
  have hq : val (mulD (scale - l.w) u.price) ≤ ask v :=
    prod_lower (diff_lower unit.le hl.w v.Uu.le) hu.price
  have hd := prod_upper hl.W (prod_upper f.E f.X v.xp.le) (mul_pos v.ep v.xp).le
  have he : val (scale - mulU l.W (mulU c.E c.X)) ≤ den v :=
    diff_lower unit.le hd (sub_pos.mp (den_pos v)).le
  dsimp only [costChecks]
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨first_ok f h hl hq,second_ok f h hq w.T⟩,
    last_ok f h hu hl hq (pair_le f hu) he⟩

end SPR.N9.WindowProof
end
