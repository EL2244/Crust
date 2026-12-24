import AnyHardCode.Basic.Circuits
import AnyHardCode.Basic.Masking
import AnyHardCode.Exponential.FalseSymmetry.LocalMaps
import AnyHardCode.Exponential.FalseSymmetry.Threshold

/-! # From distinguishers to colors

Take a distinguisher for every claim about a few points that some small circuit can refute. Its acceptance probability,
compared with a threshold, gives each tuple of points a color. The maps that preserve all these colors are the solver's
first local symmetries. None of them can be refuted, and a circuit can list them for any masked copy. This is Lemma 11.2
of the note `key-agreement-from-symmetric-actions`; it holds for any action. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Equiv Finset MulAction

variable {G X W Ω : Type} [Group G] [MulAction G X] [Bits W]

/-! ## Properties that small circuits decide -/

variable (G) in
/-- Circuits of size `T` decide `P` on the orbit of `x`, even after a fixed mask. An input `w` stands for `obj w`. -/
def Decides (obj : W → X) (x : X) (T : ℕ) (P : X → Prop) : Prop :=
  0 < T ∧ ∀ a : G, ∃ C : W → F2, HasCirc C T ∧ ∀ w (g : G), obj w = g • x → (C w = 1 ↔ P (a • g • x))

variable {obj : W → X} {x : X} {T k I : ℕ} {P Q : X → Prop}

namespace Decides

theorem congr (h : Decides G obj x T P) (iff : ∀ y, P y ↔ Q y) : Decides G obj x T Q :=
  (funext fun y => propext (iff y) : P = Q) ▸ h

theorem of_forall (pos : 0 < T) (h : ∀ y, P y) : Decides G obj x T P :=
  ⟨pos, fun _ => ⟨fun _ => 1, (IsProj.const _).hasCirc, fun _ _ _ => iff_of_true rfl (h _)⟩⟩

theorem smul (h : Decides G obj x T P) (b : G) : Decides G obj x T fun y => P (b • y) :=
  ⟨h.1, fun a => by simpa only [mul_smul] using h.2 (b * a)⟩

theorem map (h : Decides G obj x T P) (op : Prop → Prop) : Decides G obj x (2 * T) fun y => op (P y) := by
  classical
  have pos := h.1
  refine ⟨by omega, fun a => ?_⟩
  obtain ⟨C, hC, right⟩ := h.2 a
  refine ⟨_, (hC.op (t := 0) (fun c _ => if op (c = 1) then 1 else 0) (IsProj.const 0).hasCirc).mono (by omega),
    fun w g hw => ?_⟩
  simp [right w g hw]

/-- A conjunction over all partial maps on at most `k` points. -/
theorem forall_maps [Fintype Ω] [DecidableEq Ω] [MulAction G Ω] {P : Finset Ω → G → X → Prop}
    (few : 2 * Fintype.card (FewPairs Ω k) ≤ I) (each : ∀ F g, Decides G obj x T (P F g))
    (depends : ∀ F (g g' : G), (∀ p ∈ F, g • p = g' • p) → ∀ y, P F g y → P F g' y) :
    Decides G obj x (I * T) fun y => ∀ F g, #F ≤ k → P F g y := by
  classical
  have pos := (each ∅ 1).1
  have one (R : FewPairs Ω k) : Decides G obj x T fun y => ∀ F (g : G), R.1 = graphOn F (g • ·) → P F g y := by
    by_cases some : ∃ (F : Finset Ω) (g : G), R.1 = graphOn F (g • ·)
    · obtain ⟨F, g, eq⟩ := some
      refine (each F g).congr fun y => ⟨fun h F' g' eq' => ?_, fun h => h F g eq⟩
      obtain ⟨rfl, agree⟩ := graphOn_eq.1 (eq.symm.trans eq')
      exact depends F g g' agree y h
    · exact of_forall pos fun _ F g eq => (some ⟨F, g, eq⟩).elim
  refine ⟨by grw [← few]; positivity, fun a => ?_⟩
  choose C hC right using fun R => (one R).2 a
  refine ⟨_, (HasCirc.prod univ fun R _ => hC R).mono (by rw [card_univ]; nlinarith), fun w g hw => ?_⟩
  simp only [prod_eq_one_iff, mem_univ, forall_const, right _ w g hw]
  exact ⟨fun h F g small => h (.of F (g • ·) small) F g rfl, fun h R F g eq => h F g (by simpa [eq] using R.2)⟩

end Decides

/-! ## Colors -/

variable [Finite G] [Fintype Ω] [DecidableEq Ω] [MulAction G Ω] [Coded X] {S s b B : ℕ} {γ : ℝ}

/-- A copy of `y` in which the points `g • F` have been brought back to `F`, and all others are masked. -/
def pinned (F : Finset Ω) (g : G) (y : X) : Law X := masked (fixingSubgroup G (F : Set Ω)) (g⁻¹ • y)

omit [Fintype Ω] [DecidableEq Ω] [Coded X] in
theorem pinned_congr {F : Finset Ω} {g g' : G} (agree : ∀ p ∈ F, g • p = g' • p) (y : X) :
    pinned F g y = pinned F g' y := by
  have : g'⁻¹ * g ∈ fixingSubgroup G (F : Set Ω) :=
    (mem_fixingSubgroup_iff G).2 fun p hp => by rw [mul_smul, agree p hp, inv_smul_smul]
  rw [pinned, ← masked_smul this, mul_smul, smul_inv_smul, pinned]

variable (G Ω) in
/-- The numbers on which the size of the solver depends. -/
structure Sizes (obj : W → X) (k s I B b : ℕ) (γ : ℝ) : Prop where
  /-- Masking takes `s` gates. -/
  action : ∀ (g : G) m, HasCirc (fun w => codeBits m (g • obj w)) s
  maps : 2 * Fintype.card (FewPairs Ω k) ≤ I
  group : Nat.card G ≤ 2 ^ B
  gap : 0 < γ
  /-- Each estimate takes `2^b` samples. -/
  samples : B + 1 ≤ 2 ^ b * (γ / (2 * I)) ^ 2

/-- One distinguisher gives one test on pinned copies. The test accepts `x`, and rejects `μ` unless the two are alike. -/
theorem exists_test (sizes : Sizes G Ω obj k s I B b γ) (x : X) (S : ℕ) (F : Finset Ω) (μ : Law X) :
    ∃ test : Law X → Prop,
      Decides G obj x (2 * (2 ^ b * (S + s + (b + 5) ^ 2))) (fun y => test (pinned F (1 : G) y)) ∧
      test (pinned F (1 : G) x) ∧ (#F ≤ k → test μ → Alike S γ (pinned F (1 : G) x) μ) := by
  classical
  by_cases alike : #F ≤ k → Alike S γ (pinned F (1 : G) x) μ
  · exact ⟨fun _ => True, .of_forall (by positivity) fun _ => trivial, trivial, fun small _ => alike small⟩
  simp only [Alike, Indist, not_forall, not_le, Law.pr_map] at alike
  obtain ⟨small, m, D, hD, gap⟩ := alike
  let φ (ν : Law X) : ℝ := ν.pr fun y => D (codeBits m y) = 1
  -- The acceptance probability takes one value for each image of `F`.
  obtain ⟨z, hz⟩ := (Function.factorsThrough_iff (f := fun g : G => FewPairs.of F (g • ·) small) fun g => φ (pinned F g x)).1
    fun g g' same => congrArg φ (pinned_congr (graphOn_eq.1 congr($same.1)).2 x)
  have few : #(univ.image z) < I := card_image_le.trans_lt ((lt_two_mul_self Fintype.card_pos).trans_le sizes.maps)
  have many : (0 : ℝ) < I := Nat.cast_pos.2 (by omega)
  have pos : 0 < γ / (2 * I) := div_pos sizes.gap (by positivity)
  obtain ⟨θ, apart, far⟩ := exists_far_threshold (univ.image z) (u := φ (pinned F (1 : G) x)) (v := φ μ) pos <| calc
    _ ≤ 2 * I * (γ / (2 * I)) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 few) pos.le
    _ = γ := by field_simp
    _ ≤ _ := gap.le
  refine ⟨fun ν => θ ≤ φ (pinned F (1 : G) x) ↔ θ ≤ φ ν, ?_, Iff.rfl, fun _ h => (apart h).elim⟩
  refine Decides.map (P := fun y => θ ≤ φ (pinned F (1 : G) y)) ⟨by positivity, fun a => ?_⟩ (_ ↔ ·)
  have := Fintype.ofFinite G
  refine exists_threshold_circuit (Y := G) (unif (fixingSubgroup G (F : Set Ω))) (view := fun w g => obj w = g • x)
    (test := fun g h => D (codeBits m ((h : G) • (1 : G)⁻¹ • a • g • x)) = 1) (fun h => ?_) pos (fun g => ?_)
    (Nat.card_eq_fintype_card.ge.trans sizes.group) sizes.samples
  · exact ⟨_, hD.comp (sizes.action (h * a) m), fun w g hw => by rw [hw, inv_one, one_smul, mul_smul]⟩
  · have := far _ (mem_image.2 ⟨_, mem_univ _, (congrFun hz (a * g)⁻¹).symm⟩)
    rw [pinned, inv_inv, mul_smul] at this
    rwa [inv_one, one_smul]

/-- `g` preserves the colors of the tuples in `F`, as a map from `x` to `y`. -/
def Matches (color : Finset Ω → Law X → Prop) (k : ℕ) (F : Finset Ω) (g : G) (x y : X) : Prop :=
  ∀ E (a : G), #E ≤ k → (∀ p ∈ E, a • p ∈ F) → (color E (pinned E (g * a) y) ↔ color E (pinned E a x))

variable (G) in
/-- The partial maps that preserve the colors of `x`. -/
def colorPreserving (color : Finset Ω → Law X → Prop) (k : ℕ) (x : X) : LocalMaps Ω where
  Holds F σ := ∃ g : G, (∀ p ∈ F, σ p = g • p) ∧ Matches color k F g x x
  one _ := ⟨1, fun _ _ => (one_smul _ _).symm, fun _ _ _ _ => by rw [one_mul]⟩
  div := by
    rintro F F' σ τ π ⟨g, σg, hg⟩ ⟨h, τh, hh⟩ sub
    have back : ∀ q ∈ F', g⁻¹ • q ∈ F ∧ π q = h • g⁻¹ • q := σ.surjective.forall.2 fun p hp => by
      obtain ⟨mem, eq⟩ := sub p hp
      rw [eq, σg p mem, inv_smul_smul]
      exact ⟨mem, τh p mem⟩
    refine ⟨h * g⁻¹, fun q hq => (back q hq).2.trans (mul_smul ..).symm, fun E a small inside => ?_⟩
    have inside' : ∀ p ∈ E, (g⁻¹ * a) • p ∈ F := fun p hp => mul_smul g⁻¹ a p ▸ (back _ (inside p hp)).1
    rw [mul_assoc, hh E _ small inside', ← hg E _ small inside', mul_inv_cancel_left]

variable (G) in
/-- Each map of `L` extends to a mask, and on at most `k` points no circuit of size `S` tells it from a symmetry of `x`. -/
def LocalMaps.Unrefuted (L : LocalMaps Ω) (x : X) (k S : ℕ) (γ : ℝ) : Prop :=
  ∀ F σ, L.Holds F σ → ∃ g : G, (∀ p ∈ F, σ p = g • p) ∧ (#F ≤ k → Alike S γ (pinned F (1 : G) x) (pinned F g x))

/-- **The first local symmetries.** They include the true symmetries, no circuit of size `S` refutes any of them, and each
entry of their table is computed from a masked copy with about `S / γ²` gates. -/
theorem exists_colors (sizes : Sizes G Ω obj k s I B b γ) (x : X) (S : ℕ) :
    ∃ L : LocalMaps Ω, (∀ g : G, g • x = x → L.Contains (toPerm g)) ∧ L.Unrefuted G x k S γ ∧
      ∀ R, ∃ C : W → F2, HasCirc C (16 * I ^ 3 * 2 ^ b * (S + s + (b + 5) ^ 2)) ∧
        ∀ w (h : G), obj w = h • x → (C w = 1 ↔ R ∈ L.table k (toPerm h)) := by
  choose test decides accepts rejects using exists_test sizes x S
  let color (F : Finset Ω) (ν : Law X) : Prop := ∀ (E : Finset Ω) (g : G), #E ≤ k → test F (pinned E g x) ν
  have shift (E : Finset Ω) (g a : G) (y : X) : pinned E (g * a) (g • y) = pinned E a y := by
    rw [pinned, mul_inv_rev, mul_smul, inv_smul_smul, pinned]
  refine ⟨colorPreserving G color k x, fun g fixes F => ⟨g, fun _ _ => rfl, fun E a _ _ => ?_⟩, ?_, fun R => ?_⟩
  · rw [← shift E g a x, fixes]
  · rintro F σ ⟨g, agree, hg⟩
    have := (hg F 1 · (by simp) |>.2 fun _ _ _ => accepts _ _)
    rw [mul_one] at this
    exact ⟨g, agree, fun small => rejects _ _ small (this small F g small)⟩
  -- An entry of the table is decided by three nested loops over partial maps.
  have colors (F) := Decides.forall_maps sizes.maps (fun E (g : G) => decides F (pinned E g x))
    fun E g g' agree y => by rw [pinned_congr agree]; exact id
  have compare (F : Finset Ω) (g : G) : Decides G obj x _ (Matches color k F g x) :=
    Decides.forall_maps sizes.maps
      (P := fun E a y => (∀ p ∈ E, a • p ∈ F) → (color E (pinned E (g * a) y) ↔ color E (pinned E a x)))
      (fun E a => (((colors E).smul (g * a)⁻¹).map fun c => (∀ p ∈ E, a • p ∈ F) → (c ↔ color E (pinned E a x))).congr
        fun y => by rw [← shift E (g * a) 1 ((g * a)⁻¹ • y), mul_one, smul_inv_smul])
      fun E a a' agree y h inside => by
        rw [← pinned_congr agree, ← pinned_congr (g := g * a) fun p hp => by rw [mul_smul, mul_smul, agree p hp]]
        exact h fun p hp => agree p hp ▸ inside p hp
  have absent := Decides.forall_maps sizes.maps
    (fun F (g : G) => (compare F g).map fun c => ¬(R.1 = graphOn F (g • ·) ∧ c)) fun F g g' agree y h ⟨eq, hg'⟩ =>
      h ⟨eq.trans (graphOn_eq.2 ⟨rfl, agree⟩).symm, fun E a small inside => by
        rw [pinned_congr (g' := g' * a) fun p hp => by rw [mul_smul, mul_smul, agree _ (inside p hp)]]
        exact hg' E a small inside⟩
  obtain ⟨C, hC, right⟩ := (absent.map Not).2 1
  refine ⟨C, hC.mono (le_of_eq (by ring)), fun w h hw => ?_⟩
  simp only [right w h hw, one_smul, not_forall, not_not, LocalMaps.mem_table]
  constructor
  · rintro ⟨F, g, -, eq, hg⟩
    refine ⟨F, toPerm (h⁻¹ * g), ⟨h⁻¹ * g, fun _ _ => rfl, fun E a small inside => ?_⟩,
      eq.trans (graphOn_eq.2 ⟨rfl, fun p _ => by simp [mul_smul]⟩)⟩
    rw [← hg E a small inside, ← shift E h (h⁻¹ * g * a), mul_assoc, mul_inv_cancel_left]
  · rintro ⟨F, σ, ⟨g, agree, hg⟩, eq⟩
    refine ⟨F, h * g, by simpa [eq] using R.2, eq.trans (graphOn_eq.2 ⟨rfl, fun p hp => by simp [mul_smul, agree p hp]⟩),
      fun E a small inside => ?_⟩
    rw [mul_assoc, shift]
    exact hg E a small inside

end AnyHardCode
