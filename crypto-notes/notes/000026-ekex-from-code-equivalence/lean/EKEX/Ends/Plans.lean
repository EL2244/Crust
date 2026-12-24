import EKEX.Ends.Success
import EKEX.Ends.Shapes

/-! # Parameters for the solver

A plan fixes the shape of the eligible vectors and the lengths of the searches. Its conditions are inequalities between rational
numbers, which the kernel can check. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Complexity

/-- Commitments with `K` marked and `n` unmarked coordinates on codes of dimension `k`. An opening is zero on the marked coordinates,
and has `ℓ a` entries of the kind `a` on the others. -/
structure Case (p : ℕ) where
  (K n k : ℕ)
  kind : ZMod p → Fin 4
  ℓ : Fin 4 → ℕ

structure Plan where
  /-- The entries of an eligible vector on the coordinates at which the code is shortened, and on the marked ones. -/
  (outer marked : Fin 4 → ℕ)
  /-- The solver drops `d` dimensions, adds `t + 1`, and has `2 ^ P` gates. -/
  (d t P : ℕ)
  /-- It makes `L` searches among at most `high` checks. It may miss `r` of them, of which `faint` may be hard to hear. -/
  (L high r faint : ℕ)
  /-- It matches `s` checks, which repeat at most `w` columns. -/
  (s w : ℕ)
  /-- A combination of two entries has the kind `usual` with probability at most `ζ`. -/
  (usual : Fin 4) (ζ : ℚ)
  /-- Bounds on the probability that a column is a repeat, and on the deviation of the number of checks. -/
  (spread gap : ℚ)
  /-- A check is faint below `θ` times its mean chance. -/
  θ : ℚ
  /-- The result: the amplitude exceeds `price` times the observer's size on at most a share `root²` of the codes. -/
  (root price : ℚ)

variable {p : ℕ} [Modulus p] {G : GateSet}

def Case.openings (C : Case p) : Law (Fin C.K ⊕ Fin C.n → ZMod p) := (uniformOn (Shaped C.kind C.ℓ)).map (Sum.elim 0)

instance (kind : ZMod p → Fin 4) (ℓ : Fin 4 → ℕ) : Decidable (Pointed kind ℓ) := inferInstanceAs (Decidable (_ ∧ _))

namespace Plan
variable (A : Plan) (C : Case p)

def g : ℕ := ∑ a, A.outer a
def shape (a : Fin 4) : ℕ := A.outer a + (A.marked a + C.ℓ a)

/-- The length and dimension at which code equivalence is solved. -/
def N : ℕ := A.g + (C.K + C.n)
@[inherit_doc N] def h : ℕ := C.k - (A.t + 1) + A.d + A.g

/-- How often an eligible vector has a given field element of the kind `a`. -/
def frequency (a : Fin 4) : ℚ := A.shape C a / A.N C / variety C.kind a

/-- The mean number of eligible checks. -/
def mean : ℚ := ways C.kind (A.shape C) / (p : ℚ) ^ A.h C

/-- The same, times what is lost by treating the entries as independent. -/
def roughMean : ℚ := 1 / (∏ a, A.frequency C a ^ A.shape C a) / (p : ℚ) ^ A.h C

/-- The probability that a shuffle puts an eligible vector in position. -/
def share : ℚ := ways C.kind A.outer * (ways C.kind A.marked * ways C.kind C.ℓ) / ways C.kind (A.shape C)

/-- The probability that an attempt succeeds, divided by that of the listener. -/
def rate : ℚ := (A.r + 1 - A.faint) * (A.share C *
  (A.θ * (1 / ways C.kind A.marked * (p - 1) * (97 / 100 * ((999 / 1000) ^ A.d * (999 / 1000 / p) ^ A.t) / p))))

def Sizes : Prop :=
  (∑ a, A.marked a = C.K ∧ ∑ a, C.ℓ a = C.n ∧ A.N C ≤ 2 ^ 14 ∧ C.K ≤ 12 ∧ A.d + A.t ≤ 100 ∧ A.t + 66 ≤ C.k ∧ A.s ≤ 1000) ∧
  (2 * (A.h C + A.t + A.s) + 140 ≤ C.K + C.n ∧ 4 * (A.g + C.K) + 65 ≤ A.h C ∧ 2 * A.w + A.h C + A.N C / 5 + 130 ≤ A.N C) ∧
  (2 ≤ A.g + C.K ∧ 1 ≤ A.L ∧ A.L ≤ 1000 ∧ 200 ≤ A.P ∧ A.P ≤ 889)

def Kinds : Prop :=
  (Pointed C.kind C.ℓ ∧ Pointed C.kind (A.shape C)) ∧ (∀ a, variety C.kind a = 0 → A.shape C a = 0) ∧
  ((∀ x, C.kind x = A.usual → x = 0) ∧ ∑ x, A.frequency C (C.kind x) ^ 2 ≤ A.ζ ∨ A.usual = C.kind 1 ∧ 1 - A.frequency C A.usual ^ 2 ≤ A.ζ)

/-- Any `s` eligible checks are independent and tell most coordinates apart, and all ways to match them can be tried. -/
def Matches : Prop :=
  (∑ j ∈ range A.s, (A.mean C * p) ^ j) * (2 * p ^ 2 * ((1 + A.ζ) ^ A.N C / 2 ^ A.shape C A.usual) * A.roughMean C ^ 2) ≤ 1 / 1000 ∧
  (0 ≤ A.spread ∧ A.N C * (∑ x, A.frequency C (C.kind x) ^ 2) ^ A.s ≤ A.spread ^ 2) ∧
  (1 + A.spread) ^ A.N C / 2 ^ A.w * (2 * A.roughMean C ^ A.s) ≤ 1 / 1000 ∧
  (A.L * (A.L * 2)).descFactorial A.s / A.s.factorial * 2 ^ 122 ≤ 2 ^ A.P

/-- The ways to fail have probability below one half in all. -/
def Succeeds : Prop :=
  (A.mean C ≤ 1000 ∧ 0 < A.gap ∧ 2 * A.s + 2 * A.r + A.gap ≤ A.mean C + 2 ∧ A.mean C + A.gap ≤ A.high + 1) ∧
  (0 < A.share C ∧ A.high * A.share C ≤ 1 / 2 ^ 84 ∧ 0 ≤ A.θ ∧ A.θ < 1 ∧ 1 / 2 ^ 99 ≤ A.root ^ 2) ∧
  (2 * A.mean C + 1) / A.gap ^ 2 + 2 * ((287 / 1000) ^ A.L * 2 ^ A.high / 2 ^ (A.r + 1)) +
    2 * (A.mean C * (1001 / 1000 * (1002 / 1000 * (11 / 10 * (1 + 12 / 10 / 6 ^ 8) / p) ^ (A.d + A.t) / (998 / 1000 * A.root ^ 2) / (1 - A.θ) ^ 2) +
      1 / 2 ^ 20) / (A.faint + 1)) ≤ 496 / 1000

/-- The plan works against an observer whose hint can be guessed with probability `a`. -/
def Valid (a : ℚ) : Prop := A.Sizes C ∧ A.Kinds C ∧ A.Matches C ∧ A.Succeeds C ∧
  0 ≤ A.root ∧ 1000 / 2 ^ 430 ≤ A.price ∧ (106 / 10 * A.L : ℚ) ^ 2 ≤ (2 ^ A.P * A.price) ^ 2 * (A.rate C * a)

instance : Decidable (A.Sizes C) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (A.Kinds C) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (A.Matches C) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (A.Succeeds C) := inferInstanceAs (Decidable (_ ∧ _))
instance (a : ℚ) : Decidable (A.Valid C a) := inferInstanceAs (Decidable (_ ∧ _))

abbrev Coord : Type := Fin A.g ⊕ (Fin C.K ⊕ Fin C.n)

theorem card_coord : Fintype.card (A.Coord C) = A.N C := by simp [N]

open Classical in
def eligible : Finset (A.Coord C → ZMod p) := univ.filter (Shaped C.kind (A.shape C))

def search : Search p (Fin A.g) (Fin C.K) (Fin C.n) where
  InPlace z := Shaped C.kind A.outer (z ∘ Sum.inl) ∧ Shaped C.kind A.marked ((z ∘ Sum.inr) ∘ Sum.inl) ∧ Shaped C.kind C.ℓ ((z ∘ Sum.inr) ∘ Sum.inr)
  marks := uniformOn (Shaped C.kind A.marked)
  d := A.d
  t := A.t

variable {A C} {z : A.Coord C → ZMod p}

theorem mem_eligible : z ∈ A.eligible C ↔ Shaped C.kind (A.shape C) z := by simp [eligible]

theorem Sizes.total (sizes : A.Sizes C) : ∑ a, A.shape C a = Fintype.card (A.Coord C) := by
  simp only [card_coord, shape, sum_add_distrib, sizes.1.1, sizes.1.2.1]; rfl

theorem Sizes.num_eligible (sizes : A.Sizes C) : num (Shaped (I := A.Coord C) C.kind (A.shape C)) = ways C.kind (A.shape C) :=
  num_shaped sizes.total

theorem Sizes.share_eq (sizes : A.Sizes C) (s : Shaped C.kind (A.shape C) z) : (A.search C).share z = A.share C := by
  have same (y) (m : y ∈ (uniformOn (Shaped C.kind (A.shape C))).support) : (A.search C).share y = (A.search C).share z := by
    obtain ⟨σ, e⟩ := s.exists_perm ((mem_support_uniformOn ⟨z, s⟩).1 m)
    exact Eq.trans (Law.pr_congr _ fun π => by simp [search, Shaped, e]) (pr_unif_equiv (Equiv.mulLeft σ) _)
  rw [← (Law.ex_congr_support _ same).trans (Law.ex_const _ _)]
  refine (Law.ex_comm ..).trans ((Law.ex_congr _ fun π => ?_).trans (Law.ex_const _ _))
  show ((uniformOn _).map (· ∘ π)).pr (A.search C).InPlace = _
  obtain ⟨⟨marked, noise, -⟩, -⟩ := id sizes
  rw [map_uniformOn ⟨z, s⟩ (R := Shaped C.kind (A.shape C)) (f := (· ∘ π)) (fun _ k => k.comp π)
    (fun _ _ _ _ k => π.surjective.injective_comp_right k) fun y k => ⟨_, k.comp π.symm, by ext; simp⟩, pr_uniformOn ⟨z, s⟩, sizes.num_eligible,
    num_congr (P := fun y => Shaped C.kind (A.shape C) y ∧ (A.search C).InPlace y) (Q := (A.search C).InPlace)
      fun y => and_iff_right_of_imp fun k => k.1.join (k.2.1.join k.2.2), share]
  push_cast
  have pair {I J : Type} (P : (I → ZMod p) → Prop) (Q : (J → ZMod p) → Prop) :
      (num fun z : I ⊕ J → ZMod p => P (z ∘ Sum.inl) ∧ Q (z ∘ Sum.inr)) = num P * num Q :=
    (num_equiv (Equiv.sumArrowEquivProdArrow I J _) fun x => P x.1 ∧ Q x.2).trans <| by
      rw [num, Nat.card_congr Equiv.subtypeProdEquivProd, Nat.card_prod, Nat.cast_mul]; rfl
  rw [← num_shaped (I := Fin A.g) (ℓ := A.outer) (Fintype.card_fin A.g).symm,
    ← num_shaped (I := Fin C.K) (ℓ := A.marked) (by simpa using marked),
    ← num_shaped (I := Fin C.n) (ℓ := C.ℓ) (by simpa using noise), ← pair, ← pair]; rfl

theorem circuit_shaped {I : Type} [Finite I] {n : ℕ} {kind : ZMod p → Fin 4} {ℓ : Fin 4 → ℕ} (size : n ≤ 2 ^ 14) (f : Fin n → I) :
    HasCirc (fun z : I → ZMod p => Shaped kind ℓ (z ∘ f)) (2 ^ 65) := by
  have count (m : ℕ) : HasCirc (fun b : Fin n → Bool => #{i | b i = true} = m) (2 ^ 60) := by circuit
  have each (test : ZMod p → Bool) : HasCirc (fun (z : I → ZMod p) i => test (z (f i))) (2 ^ 60) :=
    (Circuit.table _ ((Fintype.card_fin n).trans_le size) fun i =>
      Circuit.after (g := fun x => test x) (s := 2 ^ 30) (by circuit) _ (Circuit.entry Circuit.input (f i))).mono (by norm_num)
  exact (Circuit.all (n := 4) (Fintype.card_fin 4).le fun a => Circuit.congr (Circuit.after (count (ℓ a)) _ (each fun x => kind x = a))
    fun z => by simp).mono (by norm_num)

theorem Sizes.finds (sizes : A.Sizes C) (pos : 0 < A.share C) : (A.search C).Finds (A.eligible C) (A.share C) := by
  obtain ⟨⟨-, -, short, few, steps, -⟩, -⟩ := id sizes
  refine ⟨fun z π k => mem_eligible.2 (((k.1.join (k.2.1.join k.2.2)).comp π.symm).congr (by simp)),
    fun z m => sizes.share_eq (mem_eligible.1 m), by exact_mod_cast pos, (card_coord A C).trans_le short, steps, ?_,
    (Samples.const (n := 64 ^ 12) (l := 2 ^ 10) _ ?_ (by circuit)).mono (by norm_num)⟩
  · rw [N] at short
    have part {n : ℕ} (ℓ : Fin 4 → ℕ) (f : Fin n → A.Coord C) (le : n ≤ 2 ^ 14) := circuit_shaped (kind := C.kind) (ℓ := ℓ) le f
    have all := Circuit.and (part A.outer Sum.inl (by omega))
      (Circuit.and (part A.marked (Sum.inr ∘ Sum.inl) (by omega)) (part C.ℓ (Sum.inr ∘ Sum.inr) (by omega)))
    exact Circuit.mono all (by norm_num)
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact (Nat.pow_le_pow_left Modulus.small.le _).trans (Nat.pow_le_pow_right (by norm_num) few)

theorem Sizes.exists_opening (sizes : A.Sizes C) (pos : 0 < A.share C) : ∃ e : Fin C.n → ZMod p, Shaped C.kind C.ℓ e :=
  exists_shaped (by simpa using sizes.1.2.1) (Nat.pos_of_ne_zero fun e => by simp [share, e] at pos)

theorem Sizes.fits (sizes : A.Sizes C) (pos : 0 < A.share C) (pointed : Pointed C.kind C.ℓ) :
    (A.search C).Fits C.openings (1 / ways C.kind A.marked) := by
  have ex := sizes.exists_opening pos
  refine ⟨fun z k => Law.mem_support_map.2 ⟨_, (mem_support_uniformOn ex).2 k.2.2, rfl⟩, fun z k => ?_,
    one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => by simp [share, e] at pos)), fun _ m c m' => ?_⟩
  · rw [← num_shaped (I := Fin C.K) (by simpa using sizes.1.1)]
    exact (mass_uniformOn k.2.1).ge
  · obtain ⟨e, k, rfl⟩ := Law.mem_support_map.1 m
    obtain ⟨e', k', same⟩ := Law.mem_support_map.1 m'
    rw [mem_support_uniformOn ex] at k k'
    exact pointed.rigid k (k'.congr fun i => congrArg _ (congrFun same (.inr i)).symm)

theorem Sizes.family (sizes : A.Sizes C) (kinds : A.Kinds C) : ∃ μ : Law (ZMod p), (∀ x, μ.mass x = A.frequency C (C.kind x)) ∧
    Family (A.eligible C) μ (∏ a, (A.frequency C a : ℝ) ^ A.shape C a) := by
  have N0 : (0 : ℝ) < A.N C := Nat.cast_pos.2 (by have := sizes.2.1.2.2; omega)
  refine ⟨.ofMass (fun x => A.frequency C (C.kind x)) (fun _ => by unfold frequency; positivity) ?_, Law.mass_ofMass _ _ _,
    fun z m => mem_eligible.2 ((mem_eligible.1 m).congr fun i => kinds.1.1.1 _),
    fun z m c k => kinds.1.2.rigid (mem_eligible.1 m) (mem_eligible.1 k), prod_pos fun a _ => ?_, fun z m => ?_⟩
  · rw [← sum_fiberwise' univ C.kind fun a => (A.frequency C a : ℝ), sum_congr rfl (g := fun a => (A.shape C a / A.N C : ℝ)) fun a _ => ?_,
      ← sum_div, ← Nat.cast_sum, sizes.total, card_coord, div_self N0.ne']
    rw [sum_const, nsmul_eq_mul, ← variety, frequency]; push_cast
    by_cases e : variety C.kind a = 0
    exacts [by simp [kinds.2.1 a e], mul_div_cancel₀ _ (Nat.cast_ne_zero.2 e)]
  · by_cases e : A.shape C a = 0
    · simp [e]
    have := Nat.pos_of_ne_zero e; have := Nat.pos_of_ne_zero (mt (kinds.2.1 a) e)
    rw [frequency]; push_cast; positivity
  · simp only [Law.mass_ofMass]
    rw [← prod_fiberwise' univ (fun i => C.kind (z i)) fun a => (A.frequency C a : ℝ)]
    exact (prod_congr rfl fun a _ => by rw [prod_const, mem_eligible.1 m a]).le

end Plan

end EKEX.Ends
