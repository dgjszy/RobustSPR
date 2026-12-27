import SPR.N9.Jump.Inflate
import SPR.N9.Jump.Exclude

/-!
# The bounded projective coordinates of the very same pair
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

def jd := P.h / (1 - P.h)
def rel (x : ℝ) := x / (1 - x) / P.jd
def jb := P.rel P.b
def jt := P.rel P.t
def jw := 1 / P.p
def h₀ := 1 + P.jd
def b₀ := 1 + P.jb * P.jd
def t₀ := 1 + P.jt * P.jd
def H₀ := P.h₀ * P.b₀
def eJ := 1 - P.jd + P.jb * P.jd
def lJ := P.eJ + P.jb * P.jd * P.h₀
def ZJ := P.H₀ - P.eJ * P.jw
def UJ := P.jw * P.h₀ * (2 * P.b₀ + P.jb * P.jd * P.jw)

theorem jdp : 0 < P.jd := div_pos P.hp (sub_pos.mpr P.h1)
theorem jwp : 0 < P.jw := one_div_pos.mpr P.pp
theorem jbp : 0 < P.jb := div_pos (div_pos P.bp (sub_pos.mpr P.b1)) P.jdp
theorem jtp : 0 < P.jt := div_pos (div_pos P.tp (sub_pos.mpr P.t1)) P.jdp
theorem hp₀ : 0 < P.h₀ := add_pos one_pos P.jdp
theorem bp₀ : 0 < P.b₀ := add_pos one_pos (mul_pos P.jbp P.jdp)
theorem tp₀ : 0 < P.t₀ := add_pos one_pos (mul_pos P.jtp P.jdp)
theorem Hp₀ : 0 < P.H₀ := mul_pos P.hp₀ P.bp₀
theorem UJp : 0 < P.UJ := mul_pos (mul_pos P.jwp P.hp₀)
  (add_pos (mul_pos (by norm_num) P.bp₀) (mul_pos (mul_pos P.jbp P.jdp) P.jwp))

theorem rel_eq {x : ℝ} (hx : x < 1) : x * (1 + P.rel x * P.jd) = P.rel x * P.jd := by
  rw [rel,div_mul_cancel₀ _ P.jdp.ne']
  have ht := sub_pos.mpr hx
  field_simp
  ring

theorem rel_order {x y : ℝ} (h : x < y) (hy : y < 1) : P.rel x < P.rel y := by
  apply div_lt_div_of_pos_right _ P.jdp
  rw [div_lt_div_iff₀ (sub_pos.mpr (h.trans hy)) (sub_pos.mpr hy)]
  linarith only [h]

theorem rel_one : P.rel P.h = 1 := div_self P.jdp.ne'
theorem h₀_eq : P.h * P.h₀ = P.jd := by
  simpa only [P.rel_one,one_mul] using! P.rel_eq P.h1
theorem b₀_eq : P.b * P.b₀ = P.jb * P.jd := P.rel_eq P.b1
theorem t₀_eq : P.t * P.t₀ = P.jt * P.jd := P.rel_eq P.t1
theorem jw_eq : P.p * P.jw = 1 := mul_one_div_cancel P.pp.ne'

theorem chart (g : P.Tests) (h : P.h ≤ 1 / 2) (hp : 3 / 2 ≤ P.p) :
    Jump.Range P.jd P.jb P.jt P.ρ P.jw := by
  refine ⟨⟨P.jdp.le,(div_le_one (sub_pos.mpr P.h1)).mpr (by linarith only [h])⟩,
    ⟨P.jbp.le,(P.rel_order P.bh P.h1).le.trans P.rel_one.le⟩,
    ⟨P.jtp.le,(P.rel_order P.th P.h1).le.trans P.rel_one.le⟩,
    ⟨P.rhop.le,g.rho1.le⟩,P.jwp.le,(div_le_iff₀ P.pp).mpr ?_⟩
  linarith only [hp]
end
end SPR.N9.Plane.Data
