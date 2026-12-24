import ThresholdCircuits.Networks.Legs
import ThresholdCircuits.Expansions.Functions
import ThresholdCircuits.Reductions.Loads
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Explicit reductions with polynomial precision

A bundle of width `N` expands into networks whose nodes have formulas of polynomial degree. The precision is `K N`,
where `K` may be as large as a power of `N`. Some terms *fail*, and each failure brings an excess of about `K N`, so
that few of the bundles in an accepted term have failed. These are the paper's explicit schemes with polynomial
precision.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Finset Shared

/-- The pairs `(K, N)` where `K ≥ 1` and `N` exceeds a large enough polynomial in `K`. -/
def wide : Filter (ℕ × ℕ) where
  sets := {s | ∃ w, PolyBounded w ∧ ∀ K ≥ 1, ∀ N ≥ w K, (K, N) ∈ s}
  univ_sets := ⟨_, .const 0, fun _ _ _ _ => trivial⟩
  sets_of_superset := fun ⟨w, hw, h⟩ sub => ⟨w, hw, fun K hK N hN => sub (h K hK N hN)⟩
  inter_sets := fun ⟨_, hw, h⟩ ⟨_, hw', h'⟩ => ⟨_, hw.add hw', fun K hK N hN =>
    ⟨h K hK N (le_self_add.trans hN), h' K hK N (le_add_self.trans hN)⟩⟩

theorem eventually_wide {P : ℕ × ℕ → Prop} :
    (∀ᶠ p in wide, P p) ↔ ∃ w, PolyBounded w ∧ ∀ K ≥ 1, ∀ N ≥ w K, P (K, N) := .rfl

theorem wide_one_le : ∀ᶠ p in wide, 1 ≤ p.1 := ⟨_, .const 0, fun _ h _ _ => h⟩

theorem wide_le {w : ℕ → ℕ} (hw : PolyBounded w) : ∀ᶠ p in wide, w p.1 ≤ p.2 := ⟨w, hw, fun _ _ _ h => h⟩

theorem wide_of_large {P : ℕ → Prop} (h : ∀ᶠ N in atTop, P N) : ∀ᶠ p in wide, P p.2 :=
  let ⟨N₀, h⟩ := eventually_atTop.1 h; ⟨_, .const N₀, fun _ _ => h⟩

/-- The precision and the width can be multiplied by constants. -/
theorem wide_scale {P : ℕ × ℕ → Prop} (h : ∀ᶠ p in wide, P p) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ᶠ p in wide, P (a * p.1, b * p.2) :=
  let ⟨w, hw, h⟩ := h
  ⟨fun K => w (a * K), hw.comp (by fun_prop), fun _ hK _ hN =>
    h _ (Nat.mul_pos ha hK) _ (le_trans hN (Nat.le_mul_of_pos_left _ hb))⟩

/-- The resources of a scheme, as functions of the width. -/
structure Budget where
  height : ℕ
  (size degree : ℕ → ℕ)
  size_le : QuasiPolyBounded size
  degree_le : PolyBounded degree

/-- What a node may cost. -/
@[simp] def Budget.cost (b : Budget) (K N : ℕ) : Cost := ⟨b.height * (K * N), b.size N, b.degree N⟩

/-- Both budgets together. -/
def Budget.add (b b' : Budget) : Budget :=
  ⟨b.height + b'.height, fun N => b.size N + b'.size N, fun N => b.degree N + b'.degree N, b.size_le.add b'.size_le,
    b.degree_le.add b'.degree_le⟩

/-- A budget with more room for size. -/
def Budget.addSize (b : Budget) (s : ℕ → ℕ) (hs : QuasiPolyBounded s := by fun_prop) : Budget :=
  { b with size := fun N => b.size N + s N, size_le := b.size_le.add hs }

theorem Budget.le_add_right {b b' : Budget} {K N : ℕ} : b.cost K N ≤ (b.add b').cost K N :=
  ⟨Nat.mul_le_mul_right _ le_self_add, le_self_add, le_self_add⟩

theorem Budget.le_add_left {b b' : Budget} {K N : ℕ} : b'.cost K N ≤ (b.add b').cost K N :=
  ⟨Nat.mul_le_mul_right _ le_add_self, le_add_self, le_add_self⟩

theorem Budget.le_addSize {b : Budget} {s hs} {K N : ℕ} : b.cost K N ≤ (b.addSize s hs).cost K N :=
  ⟨le_rfl, le_self_add, le_rfl⟩

theorem Budget.cost_mono (b : Budget) {K K' : ℕ} (h : K ≤ K') (N : ℕ) : b.cost K N ≤ b.cost K' N :=
  ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h), le_rfl, le_rfl⟩

/-- The index of a term has at most `N` bits. -/
theorem Budget.wide_size_le (b : Budget) : ∀ᶠ p in wide, b.size p.2 ≤ 2 ^ p.2 :=
  have few (s : ℕ → ℕ) (hs : QuasiPolyBounded s) : ∀ᶠ N in atTop, s N ≤ 2 ^ N := by growth
  wide_of_large (few _ b.size_le)

variable {V : Type}

/-- A term is a network with one of the loads in `B`. Beside that load, `B` lists a number of failures. -/
def IsTerm (S : Finset V) (B : Finset (Load V × ℕ)) (γ : ℝ) (R : Rounds) (b : Budget) (K N : ℕ) {ι : Type} (loc : ι → V)
    (κ : Counters) (G : (ι → Bool) → ℤ) : Prop :=
  κ.Bounded (b.size N) ∧ ∃ o ∈ B, Net S loc (N • o.1) (b.cost K N) G ∧ (o.2 - γ) * (K * N) ≤ R.excess κ

/-- Every bundle with load `σ` and width `N` expands into few terms. -/
def IsScheme (S : Finset V) (σ : Load V) (B : Finset (Load V × ℕ)) (γ : ℝ) (R : Rounds) (b : Budget) (K N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (ends : W → V × V), loadOf ends = N • σ →
    ExpandsInto R.count (wireTensor W) 1 (b.size N) (IsTerm S B γ R b K N (endLoc ends))

/-- There are schemes for `σ` whose outcomes lie in `B`, with an arbitrarily small allowance `γ`. -/
def Achieves (σ : Load V) (B : Set (Load V × ℕ)) : Prop :=
  ∃ (S : Finset V) (B₀ : Finset (Load V × ℕ)), (∀ o ∈ B₀, o ∈ B) ∧
    ∀ γ > (0 : ℝ), ∃ R b, ∀ᶠ p in wide, IsScheme S σ B₀ γ R b p.1 p.2

variable {S S' : Finset V} {σ : Load V} {B : Finset (Load V × ℕ)} {γ : ℝ} {R : Rounds} {b : Budget} {K N : ℕ}

/-- A term of an exact identity, which has no rounds and does not fail. -/
theorem IsTerm.exact {ι : Type} {loc : ι → V} {β G} (hγ : 0 < γ) (hβ : (β, 0) ∈ B)
    (net : Net S loc (N • β) (b.cost K N) G) : IsTerm S B γ (.free 0) b K N loc 0 G := by
  refine ⟨Counters.bounded_zero, _, hβ, net, ?_⟩
  simp only [Rounds.free_excess, Nat.cast_zero, zero_sub, neg_mul, neg_nonpos]
  positivity

theorem Achieves.mono {B B' : Set (Load V × ℕ)} (h : Achieves σ B) (sub : B ⊆ B') : Achieves σ B' :=
  let ⟨S, B₀, hB, h⟩ := h; ⟨S, B₀, fun o ho => sub (hB o ho), h⟩

theorem IsScheme.mono (h : IsScheme S σ B γ R b K N) (hS : S ⊆ S') : IsScheme S' σ B γ R b K N := fun W _ ends e =>
  (h W ends e).mono le_rfl le_rfl fun _ _ ⟨hκ, o, ho, net, ex⟩ => ⟨hκ, o, ho, net.mono hS le_rfl le_rfl, ex⟩

/-- Fewer wires are obtained from more by feeding zeros to the others. -/
theorem exists_restriction {W W' : Type} [Fintype W] [Fintype W'] {ends : W → V × V} {ends' : W' → V × V}
    (h : loadOf ends ≤ loadOf ends') :
    ∃ φ, IsRenaming φ (fun i j => endLoc ends j = endLoc ends' i) ∧ (fun x => wireTensor W' (φ x)) = wireTensor W := by
  obtain ⟨j, hj⟩ := exists_embedding_of_loadOf_le h
  refine ⟨fun x => Sum.elim (Function.extend j (fun w => x (.inl w)) fun _ => false)
    (Function.extend j (fun w => x (.inr w)) fun _ => false), ?_,
    funext fun x => if_congr ⟨fun h w => ?_, fun h w => ?_⟩ rfl rfl⟩
  · rintro (w | w) <;> obtain ⟨a, rfl⟩ | hw := em (∃ a, j a = w)
    · exact .inl ⟨.inl a, by simp [endLoc, hj], fun _ => by simp [j.injective.extend_apply]⟩
    · exact .inr ⟨false, fun _ => by simp [Function.extend_apply' _ _ _ hw]⟩
    · exact .inl ⟨.inr a, by simp [endLoc, hj], fun _ => by simp [j.injective.extend_apply]⟩
    · exact .inr ⟨false, fun _ => by simp [Function.extend_apply' _ _ _ hw]⟩
  · simpa only [Sum.elim_inl, Sum.elim_inr, j.injective.extend_apply] using h (j w)
  · obtain ⟨a, rfl⟩ | hw := em (∃ a, j a = w)
    · simpa only [Sum.elim_inl, Sum.elim_inr, j.injective.extend_apply] using h a
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ hw]

/-- It is enough to expand one family of wires, which may have some to spare. -/
theorem IsScheme.of_wires {W : Type} [Fintype W] (ends : W → V × V) (hσ : N • σ ≤ loadOf ends)
    (h : ExpandsInto R.count (wireTensor W) 1 (b.size N) (IsTerm S B γ R b K N (endLoc ends))) :
    IsScheme S σ B γ R b K N := by
  intro W' _ ends' e
  obtain ⟨φ, hφ, eq⟩ := exists_restriction (e.trans_le hσ)
  exact eq ▸ h.comp φ fun _ _ ⟨hκ, o, ho, net, ex⟩ => ⟨hκ, o, ho, net.comp φ hφ, ex⟩

/-- Raising the precision by a constant factor makes the prices as low as we like. -/
theorem exists_low_price (h : ∀ᶠ p in wide, IsScheme S σ B γ R b p.1 p.2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R b, R.total ≤ δ ∧ ∀ᶠ p in wide, IsScheme S σ B γ R b p.1 p.2 := by
  obtain ⟨a, ha⟩ := exists_nat_gt (R.total / δ)
  have pos : (0 : ℝ) < a := (div_nonneg R.total_nonneg hδ.le).trans_lt ha
  refine ⟨R.scale (a : ℝ)⁻¹ (by positivity), { b with height := b.height * a }, ?_, ?_⟩
  · rw [Rounds.scale_total, inv_mul_le_iff₀ pos]
    exact ((div_lt_iff₀ hδ).1 ha).le
  filter_upwards [wide_scale h (a := a) (Nat.cast_pos.1 pos) le_rfl] with p h W _ ends e
  simp only [one_mul] at h
  refine (h W ends e).mono le_rfl le_rfl fun κ G ⟨hκ, o, ho, net, ex⟩ => ⟨hκ, o, ho, by simpa [mul_assoc] using net, ?_⟩
  rw [Rounds.scale_excess, le_inv_mul_iff₀ pos]
  push_cast at ex
  linarith

end ThresholdCircuits
