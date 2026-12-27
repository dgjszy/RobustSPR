import SPR.N9.ArcRise.Weak

/-!
# Cancelling the common gain without losing the rise of the weak quotient
-/
namespace SPR.N9.ArcRise
noncomputable section
open ArcPair
variable {p q N δ k a b : ℝ} {f g F : ℝ → ℝ}

/-- The signs on opposite sides of the last gap force a strict relative rise. -/
theorem compare (hk : 0 < k) (hp : p < N) (hm : N < δ) (hq : δ < q)
    (hf : Supported p q f) (hg : Supported p q g)
    (ep : gap k f g F N δ p = 0) (eq : gap k f g F N δ q = 0)
    (ha : 0 < a) (hb : 0 < b) (he : b * f p < a * f q) :
    b * F p < a * F q := by
  have hpq := hp.trans (hm.trans hq)
  obtain ⟨d, hd, _, ht⟩ := hg.rising
  have hu : g p < g q := by linarith only [ht, mul_pos (sub_pos.mpr hpq) hd]
  unfold gap at ep eq
  have h₁ := mul_pos hf.pos hg.pos
  have h₂ := mul_pos hf.upper hg.upper
  have h₃ : F p < k * (f p * g p) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hp.trans hm)).le
    linarith only [ep, mul_pos (mul_pos hk h₁) (sub_pos.mpr hm)]
  have h₄ : k * (f q * g q) < F q := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hq).le
    linarith only [eq, mul_pos (mul_pos hk h₂) (sub_pos.mpr hm)]
  calc
    _ < b * (k * (f p * g p)) := mul_lt_mul_of_pos_left h₃ hb
    _ = k * (b * f p * g p) := by ring
    _ < k * (a * f q * g q) := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right he hg.pos |>.trans
        (mul_lt_mul_of_pos_left hu (mul_pos ha hf.upper))) hk
    _ = a * (k * (f q * g q)) := by ring
    _ < _ := mul_lt_mul_of_pos_left h₄ ha

variable {Z J H G x y : ℝ}

/-- Exact comparison after dividing out the positive difference y-x. -/
def bill (Z J H G x y : ℝ) :=
  Z * ((J - H - G) * (x * y) - H * G * (J + x + y)) -
    x * y * (J * (H + G + x + y) + x * y - H * G)

theorem cross (hx : 0 < x) (hxy : x < y)
    (he : (J + y) * arc Z H G x < (J + x) * arc Z H G y) :
    0 < bill Z J H G x y := by
  have hy := hx.trans hxy
  have id :
      ((J + x) * arc Z H G y - (J + y) * arc Z H G x) * (x * y) =
        (y - x) * bill Z J H G x y := by
    unfold bill arc
    field_simp
    ring
  exact pos_of_mul_pos_right (id ▸ mul_pos (sub_pos.mpr he) (mul_pos hx hy) :
    0 < (y - x) * bill Z J H G x y) (sub_pos.mpr hxy).le

end
end SPR.N9.ArcRise
