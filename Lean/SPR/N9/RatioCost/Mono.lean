import SPR.N9.RatioCost.Chart

/-!
# Raise a monomial and both late roots simultaneously
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Chart
variable (C : Chart)

def invTerm (k t : ℝ) (j : ℕ) (x : ℝ) := prod k t x / C.rise x ^ j
def boost (k t B H : ℝ) (j : ℕ) (x : ℝ) :=
  C.rise x ^ (4 - j) * (line k x / line B x) * (line t x / line H x)

theorem decreasing {k t : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (j : ℕ) :
    Rising C.d C.b (C.invTerm k t j C.p) (C.invTerm k t j C.b) 1 := by
  have h₀ := C.down zero_le_one le_rfl
  simp only [line,one_mul] at h₀
  have hi := C.affine.inv C.bp C.dd (by unfold d rise; ring)
  have h₁ := ((h₀.mul (C.down hk hk') C.dd C.bp).mul (C.down ht ht') C.dd C.bp).mul
    (hi.pow C.dd C.bp j) C.dd C.bp
  simpa only [invTerm,prod,one_mul,one_div,one_pow,inv_one,inv_pow,div_eq_mul_inv] using h₁

theorem increasing {k t B H : ℝ} (hk : 0 ≤ k) (hk' : k ≤ B) (hB : B ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ H) (hH : H ≤ 1) (j : ℕ) :
    Rising C.b C.d 1 (C.boost k t B H j C.b) (C.boost k t B H j C.p) := by
  have h := ((C.affine.pow C.bp C.dd (4 - j)).mul (C.quot hk hk' hB) C.bp C.dd).mul
    (C.quot ht ht' hH) C.bp C.dd
  simpa only [boost,one_pow,one_mul] using h

theorem restore {k t B H x : ℝ} (hk : k ≤ B) (hB : B ≤ 1) (ht : t ≤ H)
    (hH : H ≤ 1) (hx : 0 < x) (hx' : x < 1) {j : ℕ} (hj : j ≤ 4) :
    C.boost k t B H j x / C.invTerm k t j x = C.model B H x := by
  have hr := C.rpos hx
  have h₁ := pos (hk.trans hB) hx hx'
  have h₂ := pos (ht.trans hH) hx hx'
  rw [boost,invTerm,model,term,prod,prod,pow_sub₀ _ hr.ne' hj]
  field_simp

/-- Both bounds hold for every allowed ordinary monomial. -/
theorem mono {k t B H : ℝ} (hk : 0 ≤ k) (hk' : k ≤ B) (hB : B ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ H) (hH : H ≤ 1) {j : ℕ} (hj : j ≤ 4) :
    Below (C.model B H C.b) (C.model B H C.p) 1 (C.term k t j C.b) (C.term k t j C.p) := by
  have h := below_of_convex C.bp
    (C.decreasing hk (hk'.trans hB) ht (ht'.trans hH) j)
    (C.increasing hk hk' hB ht ht' hH j)
  rw [C.restore hk' hB ht' hH C.bp C.b1 hj,C.restore hk' hB ht' hH C.pp C.p1 hj] at h
  simpa only [invTerm,one_div,inv_div,term] using h

end Chart

end
end SPR.N9.RatioCost
