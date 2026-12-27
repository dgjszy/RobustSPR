import SPR.N9.Short.Chords
import SPR.N9.Normal.Chords
import SPR.N8.Central.Layout

/-!
# One set of six marks for the octic and nonic charts
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial Bands Ratio Short

/-- Properties common to both readings before comparing the two odd degrees. -/
structure Frame (D : Data) : Prop where
  pos : ∀ e t, 0 < t → 0 < (D.W e).eval t
  monotone : ∀ e {x y}, 0 < x → x ≤ y → (D.W e).eval x ≤ (D.W e).eval y
  zpos : ∀ e u i, 0 < D.z e u i
  bands : ∀ e u f v i j, level e i < level f j → D.z e u i < D.z f v j
  order : ∀ e i, D.z e (early i) i < D.z e (!early i) i
  wpos : ∀ i, 1 ≤ i → i ≤ 7 → 0 < D.w i
  mono : ∀ i j, 1 ≤ i → i < j → j ≤ 7 → D.w i < D.w j
  before : ∀ e u k i, 1 ≤ i → i ≤ 7 → i % 2 = e.toNat →
    i < level e k → D.w i < D.z e u k
  after : ∀ e u k i, 1 ≤ i → i ≤ 7 → i % 2 = e.toNat →
    level e k < i → D.z e u k < D.w i
  edge : ∀ e u, (D.A e u).natDegree ≤ 4
  top : ∀ e u, 0 < (D.A e u).coeff 4
  root : ∀ e u i, (D.A e u).eval (D.z e u i) = 0
  hi : (D.P false).natDegree ≤ 4
  weak : ∀ i, 1 ≤ i → i ≤ 7 → i % 2 = 1 → (D.P false).eval (D.w i) = 0

def project (D : Normal.Data) : Data := ⟨D.P,D.A,D.w,D.z⟩

theorem short {D : Data} (h : D.Valid) : Frame D :=
  ⟨h.pos,fun e _ _ hx hxy ↦ h.width_mono e hx hxy,h.zpos,h.bands,h.order,h.wpos,h.mono,
    h.before,h.after,h.edge,h.top,h.root,h.hi,h.weak false⟩

theorem regular {D : Normal.Data} (h : D.Valid) : Frame (project D) :=
  ⟨h.pos,fun e _ _ hx hxy ↦ h.width_mono e hx hxy,h.zpos,h.bands,h.order,
    fun i hi hj ↦ h.wpos i hi (by omega),
    fun i j hi hj hk ↦ h.mono i j hi hj (by omega),
    fun e u k i hi hj ↦ h.before e u k i hi (by omega),
    fun e u k i hi hj ↦ h.after e u k i hi (by omega),
    h.edge,h.top,h.root,h.deg false,fun i hi hj ↦ h.weak false i hi (by omega)⟩

def truncate {D : Normal.Data} {r : ℕ} {up : Bool} (a : Normal.Pin D r up) :
    Pin (project D) r up :=
  ⟨a.t,a.pos,a.left,fun i hi hj ↦ a.right i hi (by omega),a.before,a.after,a.sign,a.zero⟩

/-- All positions remain those of the original certificate. -/
structure Block where
  D : Data
  valid : Frame D
  low : Pin D 2 false
  high : Pin D 2 true
  mid : Pin D 3 false
  mid₂ : Pin D 3 true
  late : Pin D 4 false
  last : Pin D 4 true

end
end SPR.N9.Hub

