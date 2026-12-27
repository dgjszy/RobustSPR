import SPR.N9.Low66.Peak

/-!
# A common concave quadratic between the two cutoff positions
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

def cut (s : ℝ) := (7-10*s)/(14*s)

def charge (s k b a v : ℝ) :=
  (2*a*(1+v)+2*b*v-5*(1+v))*(2+5*(s*(5/7+v)))+
    10*k*(1+v)*(1-s*(5/7+v))

theorem cutoff {s : ℝ} (hs : 0 < s) : s*(5/7+cut s) = 1/2 := by
  unfold cut
  field_simp
  ring

theorem clear {s k b a v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) :
    0 ≤ charge s k b a v ↔ 5/2-k*edge (s*(5/7+v)) ≤ a+b*(v/(1+v)) := by
  unfold charge edge
  have hd : 0 < 2+5*(s*(5/7+v)) := by positivity
  field_simp
  constructor <;> intro hh <;> linarith only [hh]

theorem concave {s k b a x y : ℝ} (hs : 0 < s) (hx : 0 < x)
    (hxy : x ≤ y) (h : 2*(a+b) ≤ 5+2*k)
    (h₀ : 0 ≤ charge s k b a 0) (h₁ : 0 ≤ charge s k b a y) :
    0 ≤ charge s k b a x := by
  have hy := hx.trans_le hxy
  have hh := sub_nonneg.mpr hxy
  have ht := sub_nonneg.mpr h
  apply nonneg_of_mul_nonneg_left _ hy
  have he : charge s k b a x*y =
      charge s k b a 0*(y-x)+charge s k b a y*x+
      5*s*x*(y-x)*y*(5+2*k-2*(a+b)) := by unfold charge;ring
  rw [he]
  positivity

end
end SPR.N9.Low66
