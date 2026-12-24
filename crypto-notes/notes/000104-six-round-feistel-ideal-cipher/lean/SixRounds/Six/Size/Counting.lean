import SixRounds.Six.Size.Construction

/-!
# Counting the closure

Suppose that `B` has at most `t` points in each round, and that no eight or fewer of its outputs sum to zero. Then a set of
four points of `B` is determined by the sum of its outputs. It follows that every selected chain is determined by two points
of `B`, up to a bounded number of choices, and that the closure has at most `306 t²` points.
-/

noncomputable section
namespace SixRounds.Six.Size
open Cryptography Complexity

open Classical

/-! ## Counting solutions -/

/-- At most `n` things have the property `P`. -/
def Few {α : Type} (P : α → Prop) (n : ℕ) : Prop := {a | P a}.encard ≤ n

namespace Few
variable {α β : Type} {P Q : α → Prop} {m n : ℕ}

theorem mono (h : Few P m) (le : m ≤ n) (imp : ∀ a, Q a → P a) : Few Q n :=
  ((Set.encard_le_encard imp).trans h).trans (Nat.cast_le.2 le)

theorem of_finset (s : Finset α) (card : s.card ≤ n) (mem : ∀ a, P a → a ∈ s) : Few P n :=
  mono (Set.encard_coe_eq_coe_finsetCard s).le card mem

theorem or (h : Few P m) (h' : Few Q n) : Few (fun a => P a ∨ Q a) (m + n) := (Set.encard_union_le ..).trans (add_le_add h h')

theorem image (f : α → β) (h : Few P m) : Few (fun b => ∃ a, P a ∧ f a = b) m := (Set.encard_image_le f {a | P a}).trans h

/-- If each of `m` things leaves at most `n` choices, then there are at most `m n` outcomes. -/
theorem choices {R : α → β → Prop} (h : Few P m) (each : ∀ a b, R a b → Few (R a) n) :
    Few (fun b => ∃ a, P a ∧ R a b) (m * n) := by
  have finite := Set.finite_of_encard_le_coe h
  have each (a) : Few (R a) n := if h : ∃ b, R a b then each a _ h.choose_spec else of_finset ∅ n.zero_le (by simpa using h)
  calc _ = (⋃ a ∈ finite.toFinset, {b | R a b}).encard := congrArg _ (by ext; simp)
    _ ≤ ∑ a ∈ finite.toFinset, {b | R a b}.encard := Finset.set_encard_biUnion_le ..
    _ ≤ finite.toFinset.card • (n : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun a _ => each a
    _ ≤ _ := by rw [nsmul_eq_mul, ← finite.encard_eq_coe_toFinset_card, Nat.cast_mul]; exact mul_le_mul' h le_rfl

end Few

/-! ## Sums of outputs -/

variable {K W : Type} [AddCommGroup W] {F : Point K W → W} {B : Set (Point K W)} {d : Bool} {k : K} {t : ℕ}

/-- No eight or fewer points of `B` have outputs that sum to zero. -/
def Sidon (F : Point K W → W) (B : Set (Point K W)) : Prop :=
  ∀ s : Finset (Point K W), (∀ p ∈ s, p ∈ B) → s.card ≤ 8 → ∑ p ∈ s, F p = 0 → s = ∅

/-- The word `y` is the sum of at most `c` outputs of `B` in round `i`, one of which is at `b`. -/
def IsSum (F : Point K W → W) (B : Set (Point K W)) (d : Bool) (k : K) (i c : ℕ) (b y : W) : Prop :=
  ∃ Γ : Finset W, b ∈ Γ ∧ Γ.card ≤ c ∧ (∀ x ∈ Γ, pt d k i x ∈ B) ∧ ∑ x ∈ Γ, F (pt d k i x) = y

variable [Module F2 W]

theorem Joins.isSum {i j : ℕ} {x b : W} (h : Joins F B d k i j x b) :
    ∃ w, pt d k j w ∈ B ∧ IsSum F B d k i 1 b (x + w) ∨ pt d k 3 w ∈ B ∧ IsSum F B d k i 2 b (x + w) := by
  obtain ⟨hb, h | ⟨b₃, b', h₃, h', ne, eq⟩⟩ := h
  · exact ⟨_, .inl ⟨h, {b}, by simp, by simp, by simpa, by rw [Finset.sum_singleton, add_add_cancel_left]⟩⟩
  · exact ⟨b₃, .inr ⟨h₃, {b', b}, by simp, Finset.card_insert_le .., by simp [hb, h'], by rw [Finset.sum_pair ne]; xor [eq]⟩⟩

/-- A set of at most four points of `B` is determined by the sum of its outputs. -/
theorem Sidon.eq (h : Sidon F B) {s s' : Finset (Point K W)} (hs : ∀ p ∈ s, p ∈ B) (hs' : ∀ p ∈ s', p ∈ B)
    (c : s.card ≤ 4) (c' : s'.card ≤ 4) (sum : ∑ p ∈ s, F p = ∑ p ∈ s', F p) : s = s' := by
  have empty := h ((s ∪ s') \ (s ∩ s')) (by grind)
    ((Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le ..).trans (by omega)))
    (by xor [Finset.sum_sdiff (f := F) (Finset.inter_subset_union (s := s) (t := s')),
      Finset.sum_union_inter (f := F) (s₁ := s) (s₂ := s'), sum])
  ext p
  have := Finset.ext_iff.1 empty p
  grind

theorem Sidon.exists_inverse (h : Sidon F B) : ∃ inv : W → W, ∀ {d k j x}, pt d k j x ∈ B → inv (F (pt d k j x)) = x := by
  have inj : B.InjOn F := fun p hp p' hp' same =>
    Finset.singleton_injective (h.eq (by grind) (by grind) (by simp) (by simp) (by simpa))
  exact ⟨_, fun mem => inj.injective.extend_apply (·.1.input) 0 ⟨_, mem⟩⟩

theorem Sidon.eq_inputs (h : Sidon F B) {Γ₂ Γ₄ Δ₂ Δ₄ : Finset W} (g₂ : ∀ x ∈ Γ₂, pt d k 2 x ∈ B)
    (g₄ : ∀ x ∈ Γ₄, pt d k 4 x ∈ B) (d₂ : ∀ x ∈ Δ₂, pt d k 2 x ∈ B) (d₄ : ∀ x ∈ Δ₄, pt d k 4 x ∈ B)
    (cΓ : Γ₂.card + Γ₄.card ≤ 4) (cΔ : Δ₂.card + Δ₄.card ≤ 4)
    (sum : ∑ x ∈ Γ₂, F (pt d k 2 x) + ∑ x ∈ Γ₄, F (pt d k 4 x) = ∑ x ∈ Δ₂, F (pt d k 2 x) + ∑ x ∈ Δ₄, F (pt d k 4 x)) :
    Γ₂ = Δ₂ ∧ Γ₄ = Δ₄ := by
  let both (Γ₂ Γ₄ : Finset W) := Γ₂.image (pt d k 2) ∪ Γ₄.image (pt d k 4)
  have card (Γ₂ Γ₄) : (both Γ₂ Γ₄).card ≤ Γ₂.card + Γ₄.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have split (Γ₂ Γ₄) : ∑ p ∈ both Γ₂ Γ₄, F p = ∑ x ∈ Γ₂, F (pt d k 2 x) + ∑ x ∈ Γ₄, F (pt d k 4 x) := by
    rw [Finset.sum_union (Finset.disjoint_left.2 (Finset.forall_mem_image.2 (by simp))),
      Finset.sum_image fun _ _ _ _ => by simp, Finset.sum_image fun _ _ _ _ => by simp]
  have := Finset.ext_iff.1 <| h.eq (s := both Γ₂ Γ₄) (s' := both Δ₂ Δ₄)
    (Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 g₂, Finset.forall_mem_image.2 g₄⟩)
    (Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 d₂, Finset.forall_mem_image.2 d₄⟩)
    ((card ..).trans cΓ) ((card ..).trans cΔ) (by rw [split, split, sum])
  exact ⟨Finset.ext fun x => by simpa [both] using this (pt d k 2 x), Finset.ext fun x => by simpa [both] using this (pt d k 4 x)⟩

/-! ## The classes (Lemma 15.5) -/

/-- The set `B` has at most `t` points in each round, and no short sum of its outputs is zero. -/
structure Sparse (F : Point K W → W) (B : Set (Point K W)) (t : ℕ) : Prop where
  sidon : Sidon F B
  rounds (i : Fin 6) : Few (fun p : K × W => (i, p) ∈ B) t

namespace Sparse
variable (h : Sparse F B t) (d : Bool)
include h

omit [Module F2 W] in
theorem pairs (i j : ℕ) : Few (fun ((k, a, b) : K × W × W) => pt d k i a ∈ B ∧ pt d k j b ∈ B) (t ^ 2) :=
  ((h.rounds (nthRound d i)).choices fun a _ _ => (h.rounds (nthRound d j)).image fun b => (a.1, a.2, b.2)).mono (sq t).ge
    fun (k, a, b) ⟨ha, hb⟩ => ⟨(k, a), ha, (k, b), hb, rfl⟩

/-- A triple is determined by two points of `B`, up to at most four choices. -/
theorem triples : Few (fun ((k, x, b₂, b₄) : K × W × W × W) => Triple F B d k x b₂ b₄) (9 * t ^ 2) := by
  have some (i j c c' : ℕ) (le : c + c' ≤ 4) := (h.pairs d i j).choices (n := c * c')
    (R := fun (k, w, w') ((k', x, b₂, b₄) : K × W × W × W) =>
      k' = k ∧ IsSum F B d k 2 c b₂ (x + w) ∧ IsSum F B d k 4 c' b₄ (x + w')) <| by
      rintro ⟨k, w, w'⟩ ⟨_, x, _, _⟩ ⟨-, ⟨Γ₂, -, c₂, g₂, s₂⟩, Γ₄, -, c₄, g₄, s₄⟩
      refine .of_finset ((Γ₂ ×ˢ Γ₄).image (k, x, ·)) (Finset.card_image_le.trans (by simpa using Nat.mul_le_mul c₂ c₄)) ?_
      rintro ⟨_, x', b₂, b₄⟩ ⟨rfl, ⟨Δ₂, m₂, c₂', d₂, s₂'⟩, Δ₄, m₄, c₄', d₄, s₄'⟩
      obtain ⟨rfl, rfl⟩ := h.sidon.eq_inputs g₂ g₄ d₂ d₄ (by omega) (by omega) (by xor [s₂, s₄, s₂', s₄'])
      exact Finset.mem_image.2 ⟨(b₂, b₄), Finset.mem_product.2 ⟨m₂, m₄⟩, by rw [add_right_cancel (s₂.symm.trans s₂')]⟩
  refine (((some 1 5 1 1 (by omega)).or (some 1 3 1 2 (by omega))).or
    ((some 3 5 2 1 (by omega)).or (some 3 3 2 2 (by omega)))).mono (by omega) ?_
  rintro ⟨k, x, b₂, b₄⟩ ⟨left, right⟩
  obtain ⟨w, ⟨m, s⟩ | ⟨m, s⟩⟩ := left.isSum <;> obtain ⟨w', ⟨m', s'⟩ | ⟨m', s'⟩⟩ := right.isSum
  exacts [.inl (.inl ⟨(k, w, w'), ⟨m, m'⟩, rfl, s, s'⟩), .inl (.inr ⟨(k, w, w'), ⟨m, m'⟩, rfl, s, s'⟩),
    .inr (.inl ⟨(k, w, w'), ⟨m, m'⟩, rfl, s, s'⟩), .inr (.inr ⟨(k, w, w'), ⟨m, m'⟩, rfl, s, s'⟩)]

theorem y₃ : Few (fun ((k, x) : K × W) => Y₃ F B d k x) (10 * t ^ 2) := by
  refine (((h.triples d).image fun (k, x, _) => (k, x)).or
    ((h.pairs d 4 5).image fun (k, b₄, b₅) => (k, b₅ + F (pt d k 4 b₄)))).mono (by omega) ?_
  rintro ⟨k, x⟩ ⟨-, ⟨b₂, b₄, triple⟩ | ⟨b₄, h₄, h₅, -⟩⟩
  exacts [.inl ⟨(k, x, b₂, b₄), triple, rfl⟩, .inr ⟨(k, b₄, x + F (pt d k 4 b₄)), ⟨h₄, by simpa using h₅⟩, by simp⟩]

/-- A chain of class 2 comes from a triple. -/
theorem class₂ : Few (fun ((k, x, b₂) : K × W × W) => Class₂ F B d k x b₂) (9 * t ^ 2) := by
  refine ((h.triples d).image fun (k, x, b₂, _) => (k, x, b₂)).mono le_rfl ?_
  rintro ⟨k, x, b₂⟩ ⟨⟨new, ⟨_, b₄, triple⟩ | ⟨b₄, h₄, h₅, -⟩⟩, two, one⟩
  exacts [⟨(k, x, b₂, b₄), ⟨one.joins new two, triple.2⟩, rfl⟩,
    ⟨(k, x, b₂, b₄), ⟨one.joins new two, h₄, .inl (by simpa using h₅)⟩, rfl⟩]

/-- So does a chain of class 3. -/
theorem class₂₃ : Few (fun ((k, x₃, x₄) : K × W × W) => Class₂₃ F B d k x₃ x₄) (18 * t ^ 2) := by
  obtain ⟨inv, hinv⟩ := h.sidon.exists_inverse
  refine (((h.class₂ d).image fun (k, x, b₂) => (k, x, b₂ + F (pt d k 3 x))).or
    ((h.triples d).image fun (k, x, b₂, b₄) => (k, inv (b₂ + b₄), b₂ + F (pt d k 3 x)))).mono (by omega) ?_
  rintro ⟨k, x₃, _⟩ ⟨x, b₂, h₂, rfl, rfl | ⟨b₄, ⟨y, four, five⟩, ⟨-, two, one⟩, three, eq⟩⟩
  exacts [.inl ⟨(k, x₃, b₂), h₂, rfl⟩,
    .inr ⟨(k, x, b₂, b₄), ⟨one.joins y.1 two, five.joins y.1 four⟩, by simp [← eq, hinv three]⟩]

/-- A chain of class 1 comes from two points of `B`, from a triple, from three outputs of round 4 with a given sum, or from the
mirror image of a triple. -/
theorem class₁ : Few (fun ((k, x, b₄) : K × W × W) => Class₁ F B d k x b₄) (25 * t ^ 2) := by
  obtain ⟨inv, hinv⟩ := h.sidon.exists_inverse
  have three := (h.pairs d 3 5).choices (n := 6)
    (R := fun (k, b₃, b₅) ((k', x, b₄) : K × W × W) => k' = k ∧ ∃ (Γ : Finset W) (b : W), Γ.card ≤ 3 ∧ (∀ y ∈ Γ, pt d k 4 y ∈ B) ∧
      ∑ y ∈ Γ, F (pt d k 4 y) = b₃ + b₅ ∧ b₄ ∈ Γ ∧ b ∈ Γ.erase b₄ ∧ x = b₅ + F (pt d k 4 b)) <| by
      rintro ⟨k, b₃, b₅⟩ ⟨_, _, _⟩ ⟨-, Γ, -, c, g, s, -⟩
      refine .of_finset (Γ.biUnion fun b₄ => (Γ.erase b₄).image fun b => (k, b₅ + F (pt d k 4 b), b₄)) ?_ ?_
      · exact (Finset.card_biUnion_le_card_mul _ _ 2 fun b hb =>
          Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hb]; omega)).trans (by omega)
      rintro ⟨_, _, b₄⟩ ⟨rfl, Δ, b, c', g', s', m₄, m, rfl⟩
      obtain ⟨-, rfl⟩ := h.sidon.eq_inputs (Γ₂ := ∅) (Δ₂ := ∅) (by simp) g (by simp) g'
        (by simp; omega) (by simp; omega) (by rw [s, s'])
      exact Finset.mem_biUnion.2 ⟨b₄, m₄, Finset.mem_image.2 ⟨b, m, rfl⟩⟩
  refine ((((h.pairs d 4 5).image fun (k, b₄, b₅) => (k, b₅ + F (pt d k 4 b₄), b₄)).or
    ((h.triples d).image fun (k, x, _, b₄) => (k, x, b₄))).or
    (three.or ((h.triples !d).image fun (k, b, b₅, b₃) => (k, b₅ + F (pt d k 4 b), inv (b₃ + b₅))))).mono (by omega) ?_
  rintro ⟨k, x, b₄⟩ ⟨⟨new, y⟩, four, five⟩
  by_cases old : pt d k 5 (x + F (pt d k 4 b₄)) ∈ B
  · exact .inl (.inl ⟨(k, b₄, _), ⟨four, old⟩, by simp⟩)
  obtain ⟨b₂, _, triple⟩ | ⟨b, hb, joins⟩ := y
  · exact .inl (.inr ⟨(k, x, b₂, b₄), ⟨triple.1, five.joins new four⟩, rfl⟩)
  by_cases other : ∃ b₃ b', pt d k 3 b₃ ∈ B ∧ pt d k 4 b' ∈ B ∧ b' ≠ b ∧ x + F (pt d k 4 b₄) = b₃ + F (pt d k 4 b')
  · obtain ⟨b₃, b', h₃, h', ne, eq⟩ := other
    have h₅ : pt d k 5 (x + F (pt d k 4 b)) ∈ B := by simpa using joins.1
    have ne₁ : b₄ ≠ b := fun e => old (e ▸ h₅)
    have ne₂ : b₄ ≠ b' := by rintro rfl; exact new (add_right_cancel eq ▸ h₃)
    refine .inr (.inl ⟨(k, b₃, _), ⟨h₃, h₅⟩, rfl, {b₄, b', b}, b, Finset.card_le_three, by simp [four, h', hb], ?_, by simp,
      by simp [ne₁.symm], by simp⟩)
    rw [Finset.sum_insert (by simp [ne₁, ne₂]), Finset.sum_pair ne]
    xor [eq]
  obtain ⟨b₃, b', ⟨h₃, h', shared⟩, eq⟩ := five.resolve_left old
  obtain rfl : b' = b := by_contra fun ne => other ⟨b₃, b', h₃, h', ne, eq⟩
  have mirror := shared.resolve_left fun j => by rw [Joins, ← eq] at j; exact j.2.elim old other
  have out : b₃ + (x + F (pt d k 4 b')) = F (pt d k 4 b₄) := by xor [eq]
  exact .inr (.inr ⟨(k, b', _, b₃), ⟨joins, mirror⟩, by simp [out, hinv four]⟩)

theorem opens : Few (fun ((k, x₃, x₄) : K × W × W) => Opens F B d k x₃ x₄) (43 * t ^ 2) :=
  ((h.class₁ d).or ((h.class₂₃ !d).image fun (k, x₄, x₃) => (k, x₃, x₄))).mono (by omega)
    fun (k, x₃, x₄) => Or.imp_right fun c => ⟨(k, x₄, x₃), c, rfl⟩

/-- There are at most `87 t²` selected chains. -/
theorem selected : Few (fun ((k, x₃, x₄) : K × W × W) => Selected F B d k x₃ x₄) (87 * t ^ 2) :=
  ((h.pairs d 3 4).or ((h.opens d).or ((h.opens !d).image fun (k, x₄, x₃) => (k, x₃, x₄)))).mono (by omega)
    fun (k, x₃, x₄) => Or.imp (fun c => ⟨c.1, c.2.1⟩) (Or.imp_right fun c => ⟨(k, x₄, x₃), c, rfl⟩)

/-! ## The rounds -/

theorem in₁ : Few (fun ((k, x) : K × W) => In₁ F B d k x) (t + 87 * t ^ 2) :=
  ((h.rounds (nthRound d 1)).or ((h.selected d).image fun (k, x₃, x₄) => (k, x₃ + F (pt d k 2 (x₄ + F (pt d k 3 x₃)))))).mono
    le_rfl fun (k, _) => Or.imp_right fun ⟨x₃, x₄, sel, eq⟩ => ⟨(k, x₃, x₄), sel, by rw [eq]⟩

theorem in₂ : Few (fun ((k, x) : K × W) => In₂ F B d k x) (t + 44 * t ^ 2) := by
  refine ((h.rounds (nthRound (!d) 5)).or
    (((h.pairs d 3 4).or (h.opens d)).image fun (k, x₃, x₄) => (k, x₄ + F (pt d k 3 x₃)))).mono (by omega) ?_
  rintro ⟨k, x⟩ ((old | ⟨b₄, b₃, ⟨h₄, h₃, -⟩, rfl⟩) | ⟨x₃, x₄, opens, rfl⟩)
  exacts [.inl old, .inr ⟨(k, b₃, b₄), .inl (by simpa using And.intro h₃ h₄), by simp⟩, .inr ⟨(k, x₃, x₄), .inr opens, rfl⟩]

theorem in₃ : Few (fun ((k, x) : K × W) => In₃ F B d k x) (t + 19 * t ^ 2) :=
  (((h.rounds (nthRound d 3)).or (h.y₃ d)).or ((h.class₂ !d).image fun (k, y, b₅) => (k, b₅ + F (pt d k 4 y)))).mono (by omega)
    fun (k, _) => Or.imp_right fun ⟨y, b₅, c, eq⟩ => ⟨(k, y, b₅), c, by rw [eq]⟩

/-- **The closure has at most `306 t²` points.** With `Generic.closed`, this is Proposition 15.1. -/
theorem few_closure : Few (· ∈ closure F B) (306 * t ^ 2) := by
  have half (d) := ((h.in₁ d).image (nthRound d 1, ·)).or
    (((h.in₂ d).image (nthRound d 2, ·)).or ((h.in₃ d).image (nthRound d 3, ·)))
  have : t ≤ t ^ 2 := Nat.le_self_pow (by omega) t
  refine ((half true).or (half false)).mono (by omega) ?_
  rintro ⟨i, p⟩ ⟨d, mem⟩
  cases d <;> [right; left] <;>
    exact mem.imp (fun m => ⟨p, m.2, by rw [← m.1]⟩) (Or.imp (fun m => ⟨p, m.2, by rw [← m.1]⟩) fun m => ⟨p, m.2, by rw [← m.1]⟩)

end Sparse

end SixRounds.Six.Size
