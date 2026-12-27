import SPR.General.RadiusBound.RationalTestData
import SPR.General.RadiusBound.Bernstein

/-!
# Frozen integer Bernstein inputs

All entries are exact integers. The power coefficients are stored in
ascending order. The closed partitions use the dyadic subdivision trees
of the G151 Bernstein verification.
-/
namespace SPR.General.RadiusBound.RationalTest

open IntPoly Bernstein

/-- Integer power coefficients of sign test 0. -/
def test0 : IntPoly :=
  [37855892788591329280000, 1211796391828869939200000, 17077716992322228879360000,
    140483354712091005091840000, 757004178923700293959680000, 2847942194661696354467840000,
    7819896079801795266600960000, 16390296592525444442193920000, 28057487761312713253478400000,
    43470486701097628277002240000, 66380151475455312934225920000, 97743430004126832980357120000,
    126568353292226069415557120000, 134845632647274135414584320000,
    116641440516985733630993920000, 85547620393049505951191040000, 58954543888864772693547520000,
    41866408723789406183816960000, 29567911757211795146308480000, 18574179376521726767312640000,
    9659915946852546837366400000, 4108761982921445095437760000, 1478228875264476166926240000,
    478808356247357002769280000, 145813952902947755341600000, 40684288687318648209520000,
    9695196371809301772440000, 1862860608091504416400000, 281000400200858712680000,
    32988333123339147420000, 2941414367675781250000, 180371093750000000000, 5636596679687500000]

/-- Integer power coefficients of sign test 1. -/
def test1 : IntPoly :=
  [1359688536057043353600000, 15709729612010015621120000, 69657408820127152701440000,
    80456997410753332838400000, -509704872756701349969920000, -2413856222051298706145280000,
    -3429591089771973393408000000, 4572825258666348624773120000, 26466631400848231198842880000,
    42953880286401803047055360000, 16247341778849430511769600000, -54703047655243651793776640000,
    -102242249211352902395914240000, -61842349435740178131850240000,
    34414274693739513393410560000, 91165270754950494048808960000, 68409766747647603794250240000,
    13275707183577104495499520000, -17733738495383441023763840000, -16824240872326925591473920000,
    -5922317170143320070053760000, 206405070336376290123840000, 1144522907265516454540000000,
    556583981021425055562880000, 154046829577462748812320000, 32811733933179010337040000,
    7955076166195093274440000, 2238374313753504290160000, 511990935027113774920000,
    80112620611778108100000, 8161178148533763590000, 512207031250000000000, 16006469726562500000]

/-- Integer power coefficients of sign test 2. -/
def test2 : IntPoly :=
  [3152366428845634682880000, 51781924968741563596800000, 408601639803538213109760000,
    2022674367437625531760640000, 6973438256977948674375680000, 17988632782281735749386240000,
    37987774044246565259100160000, 74103988353281258686545920000, 143139511195484400153292800000,
    257207760955747056351907840000, 385399550153021254284472320000,
    449787432026754526693560320000, 402439855268873916485432320000,
    296079652160115334665323520000, 227297391333721838540549120000,
    218563787527554446439280640000, 210353309517076575148325120000,
    158966419101687205996501760000, 85568577607808401030042880000, 30763018731060957624387840000,
    6636424569940545004561600000, 854645212134717409108160000, 387895394457223720831040000,
    306426559687809402161280000, 124614266085457071733200000, 25995904788510092931120000,
    1866641981210790239440000, -328461000129800630800000, -78934177092694023620000,
    -3310252778948896180000, 586530045656037700000, 69531250000000000000, 2172851562500000000]

/-- Integer power coefficients of sign test 3. -/
def test3 : IntPoly :=
  [9266662597656250, 335760616845354960, 5522044704921543840, 55340281703613188160,
    385762585956252117560, 2045255860958640417920, 8873995139725051663360,
    33258315037371516802560, 110056720135732666376480, 319076073456101877021440,
    797175432344232647559680, 1705207530088059010677760, 3154313902674739595713920,
    5163486015408543352586240, 7665380407946969692487680, 10432813288120796328181760,
    12909262304744524007984640, 14262317348117239035473920, 13867498989216933715763200,
    11805618572618155525652480, 8813762400350840182876160, 5780071649604469664153600,
    3313364661569696809615360, 1636414531367191885250560, 680421791845594442915840,
    231031424448040062484480, 61504076057444589895680, 12069486804085565030400,
    1559191053605704335360, 100000000000000000000]

/-- Positive scale used for the Bernstein net on the affine chart. -/
def affineScale : ℤ := 77636318760

/-- Degree 29 Bernstein net on the chart `t = 2*u - 1`, on the same scale. -/
def affineControls : IntPoly :=
  [312870966365635202725200, 18233307746868164313963600, -61309690437782447314196400,
    127363412293775879241534800, -188837486198209321509735600, 220268713733285882297546320,
    -312848521845740600590686640, 781054165362955874668906320, -1915233348577884263959883440,
    3258271304035862818488217680, -3879988930941918269711989680, 6705364648315756684930228560,
    -24828663600453682693451690160, 72783294398060358118689917520,
    -132666401268648083940330667440, 182316022086034121895118068560,
    -493962907667103898185545388720, 2089269883325148297037762462800,
    -6255620948341799121117481902000, 13181212385472718161522690930000,
    -29453278114271740365463750350000, 108157464875340103850119743250000,
    -433460543640036140204998848750000, 1469977364649102549029413731250000,
    -4704097579959370697967108468750000, 16846863032612745613881357031250000,
    -68689130747739272116634792968750000, 300080909503537559369425019531250000,
    -1416918922710402456591633105468750000, 7978461688657061469313246582031250000]

private def partition0 : Partition :=
  (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split .leaf .leaf) .leaf))

private def partition1 : Partition :=
  .leaf

private def partition2 : Partition :=
  (.split .leaf (.split (.split .leaf .leaf) .leaf))

private def partition3 : Partition :=
  (.split (.split .leaf .leaf) (.split .leaf .leaf))

private def partition4 : Partition :=
  (.split .leaf (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) .leaf)))

private def partition5 : Partition :=
  (.split .leaf (.split .leaf .leaf))

private def partition6 : Partition :=
  (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) .leaf))) .leaf)

/-- The homogeneous half-line net has the power coefficients divided by
the binomial factors and multiplied by the degree factorial. -/
def halfControls (p : IntPoly) (sign : ℤ) : IntPoly :=
  tabulate 32 fun j ↦ p.coeff j * sign^j * (j.factorial : ℤ) * ((32-j).factorial : ℤ)

/-- Expanding the Bernstein basis in exact integer polynomial arithmetic. -/
def affineExpansion (n : ℕ) (f : IntPoly) : IntPoly :=
  sum ((List.range (n+1)).map fun j : ℕ ↦
    scale ((n.choose j : ℤ) * control f j)
      (mul (pow [1, -1] (n-j)) (pow [0, 1] j)))

private theorem eval_affineExpansion (n : ℕ) (f : IntPoly) (u : ℝ) :
    eval u (affineExpansion n f) = blend (1-u) u (fun j ↦ (control f j : ℝ)) n 0 := by
  unfold affineExpansion
  rw [eval_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    blend_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [IntPoly.eval_pow]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel normalization compares the fixed integer coefficient lists.
theorem test0_identity : test0 = formula0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel normalization compares the fixed integer coefficient lists.
theorem test1_identity : test1 = formula1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel normalization compares the fixed integer coefficient lists.
theorem test2_identity : test2 = formula2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel normalization compares the fixed integer coefficient lists.
theorem test3_identity :
    mul [1, 0, -1] test3 = formula3Numerator := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Reduce the degree-29 Bernstein expansion over exact integers.
private theorem affine_identity :
    affineExpansion 29 affineControls ++ [0] = scale affineScale (comp [-1, 2] test3) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Kernel reduction evaluates the finite subdivision tree on integer controls.
private theorem accepted0neg : check 32 partition0 (halfControls test0 (-1)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Kernel reduction evaluates the finite subdivision tree on integer controls.
private theorem accepted0pos : check 32 partition1 (halfControls test0 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Kernel reduction evaluates the finite subdivision tree on integer controls.
private theorem accepted1neg : check 32 partition2 (halfControls test1 (-1)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Kernel reduction evaluates the finite subdivision tree on integer controls.
private theorem accepted1pos : check 32 partition3 (halfControls test1 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Kernel reduction evaluates the finite subdivision tree on integer controls.
private theorem accepted2neg : check 32 partition4 (halfControls test2 (-1)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Kernel reduction evaluates the finite subdivision tree on integer controls.
private theorem accepted2pos : check 32 partition5 (halfControls test2 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Kernel reduction evaluates the finite subdivision tree on integer controls.
private theorem accepted3 : check 29 partition6 affineControls = true := by
  decide +kernel

private theorem half_evaluation {p : IntPoly} {s : ℤ} (hp : p.length ≤ 33)
    {v : ℝ} (hv : 0 ≤ v) :
    (Nat.factorial 32 : ℝ)*eval ((s : ℝ)*v) p =
      (1+v)^32 * blend (1-v/(1+v)) (v/(1+v))
        (fun j ↦ (control (halfControls p s) j : ℝ)) 32 0 := by
  let u := v/(1+v)
  have h₁ : 0 < 1+v := by linarith
  have he : blend 1 v (fun j ↦ (control (halfControls p s) j : ℝ)) 32 0 =
      (1+v)^32 * blend (1-u) u (fun j ↦ (control (halfControls p s) j : ℝ)) 32 0 := by
    rw [← blend_coordinates_mul]
    dsimp [u]
    rw [show (1+v)*(1-v/(1+v))=1 by field_simp [h₁.ne']; ring,
      mul_div_cancel₀ _ h₁.ne']
  have hs : (∑ j ∈ Finset.range (32+1), (Nat.choose 32 j : ℝ)*1^(32-j)*v^j*
      (control (halfControls p s) (0+j) : ℝ)) = (Nat.factorial 32 : ℝ) *
        eval ((s : ℝ)*v) p := by
    rw [eval_eq_sum _ _ 33 hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ 32 := by have := Finset.mem_range.mp hj; omega
    rw [Nat.zero_add, halfControls, control_tabulate _ hj']
    push_cast
    rw [one_pow, mul_one, mul_pow]
    have hh : (Nat.choose 32 j : ℝ) * (j.factorial : ℝ) * ((32-j).factorial : ℝ) =
        (Nat.factorial 32 : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
    rw [← hh]
    ring
  rw [← he, blend_eq_sum, hs]


private theorem continuous_blend (f : ℕ → ℝ) (n i : ℕ) :
    Continuous (fun u : ℝ ↦ blend (1-u) u f n i) := by
  induction n generalizing i with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [blend]
    exact ((continuous_const.sub continuous_id).mul (ih i)).add (continuous_id.mul (ih (i+1)))

-- Do not expand the recursive Bernstein blend while unifying its positivity proof.
attribute [local irreducible] blend

private theorem half_positive {p : IntPoly} {s : ℤ} {tree : Partition}
    (h : check 32 tree (halfControls p s) = true) (hp : p.length ≤ 33) {v : ℝ} (hv : 0 ≤ v) :
    0 < eval ((s : ℝ)*v) p := by
  have h₁ : 0 < 1+v := by linarith
  have hu : 0 ≤ v/(1+v) := div_nonneg hv h₁.le
  have hu' : v/(1+v) ≤ 1 := (div_le_iff₀ h₁).2 (by linarith)
  have hpos := mul_pos (pow_pos h₁ 32) (check_sound 32 tree (halfControls p s) h hu hu')
  rw [← half_evaluation hp hv] at hpos
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

private theorem half_lower_bound {p : IntPoly} {s : ℤ} {tree : Partition}
    (h : check 32 tree (halfControls p s) = true) (hp : p.length ≤ 33) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : ℝ, 0 ≤ v → m*(1+v)^32 ≤ eval ((s : ℝ)*v) p := by
  let g (u : ℝ) := blend (1-u) u (fun j ↦ (control (halfControls p s) j : ℝ)) 32 0
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_isMinOn
    ⟨0, by constructor <;> norm_num⟩ (continuous_blend _ 32 0).continuousOn
  have hxpos : 0 < g x := check_sound 32 tree (halfControls p s) h hx.1 hx.2
  have hN : 0 < (Nat.factorial 32 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨g x/(Nat.factorial 32 : ℝ), div_pos hxpos hN, fun v hv ↦ ?_⟩
  have h₁ : 0 < 1+v := by linarith
  have hu : v/(1+v) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hv h₁.le, (div_le_iff₀ h₁).2 (by linarith)⟩
  have he := mul_le_mul_of_nonneg_left (hmin hu) (pow_nonneg h₁.le 32)
  change _ ≤ (1+v)^32 * blend (1-v/(1+v)) (v/(1+v)) _ 32 0 at he
  rw [← half_evaluation hp hv] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ hN]
  simpa only [mul_comm (g x), mul_comm _ (Nat.factorial 32 : ℝ)] using he

private theorem two_half_lower_bound {p : IntPoly} {l r : Partition}
    (hl : check 32 l (halfControls p (-1)) = true)
    (hr : check 32 r (halfControls p 1) = true) (hp : p.length ≤ 33) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : ℝ, m*(1+|v|)^32 ≤ eval v p := by
  obtain ⟨a, ha, hL⟩ := half_lower_bound hl hp
  obtain ⟨b, hb, hR⟩ := half_lower_bound hr hp
  refine ⟨min a b, lt_min ha hb, fun v ↦ ?_⟩
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_right (min_le_right a b) (by positivity)).trans
      (by simpa using hR v hv)
  · rw [abs_of_nonpos hv]
    exact (mul_le_mul_of_nonneg_right (min_le_left a b) (by positivity)).trans
      (by simpa using hL (-v) (neg_nonneg.mpr hv))

/-- The left-side test is uniformly positive after homogeneous normalization. -/
theorem test1_lower_bound : ∃ m : ℝ, 0 < m ∧ ∀ v : ℝ, m*(1+|v|)^32 ≤ eval v test1 :=
  two_half_lower_bound accepted1neg accepted1pos (by decide)

/-- The right-side test is uniformly positive after homogeneous normalization. -/
theorem test2_lower_bound : ∃ m : ℝ, 0 < m ∧ ∀ v : ℝ, m*(1+|v|)^32 ≤ eval v test2 :=
  two_half_lower_bound accepted2neg accepted2pos (by decide)

/-- G151's first cleared polynomial is positive on the entire real line. -/
theorem test0_pos (v : ℝ) : 0 < eval v test0 := by
  rcases le_total 0 v with h | h
  · simpa using half_positive accepted0pos (by decide) h
  · simpa using half_positive accepted0neg (by decide) (neg_nonneg.mpr h)

/-- G151's left-side slack polynomial is positive on the entire real line. -/
theorem test1_pos (v : ℝ) : 0 < eval v test1 := by
  rcases le_total 0 v with h | h
  · simpa using half_positive accepted1pos (by decide) h
  · simpa using half_positive accepted1neg (by decide) (neg_nonneg.mpr h)

/-- G151's right-side slack polynomial is positive on the entire real line. -/
theorem test2_pos (v : ℝ) : 0 < eval v test2 := by
  rcases le_total 0 v with h | h
  · simpa using half_positive accepted2pos (by decide) h
  · simpa using half_positive accepted2neg (by decide) (neg_nonneg.mpr h)

/-- G151's fourth polynomial is positive on the entire closed reciprocal chart. -/
theorem test3_pos {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) : 0 < eval t test3 := by
  let u := (t+1)/2
  have hp := check_sound 29 partition6 affineControls accepted3 (u := u) (by dsimp [u]; linarith)
    (by dsimp [u]; linarith)
  have hpad (p : IntPoly) : eval u (p ++ [0]) = eval u p := by
    induction p with
    | nil => simp
    | cons a p ih => simp [ih]
  rw [← eval_affineExpansion, ← hpad, affine_identity, eval_scale, eval_comp] at hp
  have hu : eval u [-1, 2] = t := by simp [u]
  rw [hu] at hp
  exact pos_of_mul_pos_right hp (by norm_num [affineScale])

end SPR.General.RadiusBound.RationalTest
