import ConcreteGap.Circuit.Finish
import ConcreteGap.Circuit.Labels
import ConcreteGap.Protocol.Uniform

/-!
# The coins by name

Every coin of the protocol gets a name of its own, which begins with its owner.
-/

noncomputable section
namespace ConcreteGap.Parameters
open Complexity Circuit Layout
open Finset hiding ext

variable (p : Parameters)

/-- One coin of the protocol. -/
inductive Coin
  | sampler (i : Fin (p.samplerLength 0))
  | hash (i : Fin (p.hashLength 0))
  | offset (i : Fin (p.samplerLength 1))
  | string (i : p.Bit)
  | position (v : p.visits) (i : Fin p.a)
  | shift (b : p.allBuckets) (i : Fin p.a)
  | order (b : p.allBuckets) (k : Fin p.a) (i : Fin (p.a + p.W))
  | spareTile (v : p.visits) (i : Fin p.a)
  | label (b : p.allBuckets) (l : Fin 2) (i : Fin (p.a + 1))
  | spareLabel (v : p.visits) (l : Fin (p.label v.1.1).length)
  | setting (X : Party) (s : p.switches) (x : Point p.a)
  | spareTurn (X : Party) (v : p.visits) (n : Fin (p.depth v.1.1))

variable {p} in
/-- Its name. -/
def Coin.name : p.Coin → Name
  | sampler i => (alice, 0, [], 0, 0, i)
  | hash i => (alice, 1, [], 0, 0, i)
  | offset i => (alice, 2, [], 0, 0, i)
  | string i => (alice, 3, [], i.1.1, num i.1.2, i.2.1 * p.code.blockLength + i.2.2)
  | position v i => (alice, 4, [], v.1.1, v.1.2, i)
  | shift b i => (bob, 5, b.1.1, b.1.2, 0, i)
  | order b k i => (bob, 6, b.1.1, b.1.2, k, i)
  | spareTile v i => (bob, 7, [], v.1.1, v.1.2, i)
  | label b l i => (alice, 8, b.1.1, b.1.2, l, i)
  | spareLabel v l => (alice, 9, [], v.1.1, v.1.2, l)
  | setting X s x => (X, 10, s.1.1, s.1.2, 0, num x)
  | spareTurn X v n => (X, 11, [], v.1.1, v.1.2, n)

/-- All coins together. -/
def assemble (r : p.Coin → F2) : p.Coins :=
  ((fun i => r (.sampler i), fun i => r (.hash i), fun i => r (.offset i)), fun i => r (.string i),
    fun v i => r (.position v i),
    (fun b => (fun i => r (.shift b i), fun k i => r (.order b k i)), fun v i => r (.spareTile v i)),
    (fun b => (fun i => r (.label b.1 b.2 i.castSucc), r (.label b.1 b.2 (.last _))), fun i => r (.spareLabel i.1 i.2)),
    fun X => (fun s => r (.setting X s.1 s.2), fun i => r (.spareTurn X i.1 i.2)))

theorem assemble_bijective : p.assemble.Bijective := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun r => fun
    | .sampler i => r.1.1 i
    | .hash i => r.1.2.1 i
    | .offset i => r.1.2.2 i
    | .string i => r.2.1 i
    | .position v i => r.2.2.1 v i
    | .shift b i => (r.2.2.2.1.1 b).1 i
    | .order b k i => (r.2.2.2.1.1 b).2 k i
    | .spareTile v i => r.2.2.2.1.2 v i
    | .label b l i => i.lastCases (r.2.2.2.2.1.1 (b, l)).2 (r.2.2.2.2.1.1 (b, l)).1
    | .spareLabel v l => r.2.2.2.2.1.2 ⟨v, l⟩
    | .setting X s x => (r.2.2.2.2.2 X).1 (s, x)
    | .spareTurn X v n => (r.2.2.2.2.2 X).2 ⟨v, n⟩, fun r => funext fun c => ?_, fun r => ?_⟩
  · cases c with
    | label b l i => induction i using Fin.lastCases <;> simp [assemble]
    | _ => rfl
  · simp [assemble]

theorem Coin.name_injective : (Coin.name (p := p)).Injective := by
  intro c d same
  cases c <;> cases d <;> simp only [Coin.name, Prod.mk.injEq, Nat.reduceEqDiff, false_and, and_false, true_and] at same
  case string.string i k =>
    have block := congrArg (· / p.code.blockLength) same.2.2
    simp only [mul_add_div _ (Fin.is_lt _)] at block
    exact congrArg _ (Prod.ext (Prod.ext (Fin.ext same.1) (num_injective same.2.1))
      (Prod.ext (Fin.ext block) (Fin.ext (by simpa [block] using same.2.2))))
  case spareLabel.spareLabel v l v' l' =>
    obtain rfl : v = v' := Subtype.ext (Prod.ext same.1 same.2.1)
    rw [Fin.ext same.2.2]
  case spareTurn.spareTurn X v n X' v' n' =>
    obtain rfl : v = v' := Subtype.ext (Prod.ext same.2.1 same.2.2.1)
    rw [same.1, Fin.ext same.2.2.2]
  all_goals congr 1 <;> simp only [Fin.ext_iff, Subtype.ext_iff, Prod.ext_iff, ← num_injective.eq_iff, same, and_self]

/-- The names of one kind whose three numbers lie in given ranges. -/
def box (X : Party) (kind : ℕ) (y : List F2) (I : Finset ℕ) (m n : ℕ) : Finset Name :=
  {X} ×ˢ {kind} ×ˢ {y} ×ˢ I ×ˢ range m ×ˢ range n

/-- The coins that Alice publishes: the first seed and the string. -/
def published : Finset Name :=
  box alice 0 [] {0} 1 (p.samplerLength 0) ∪ box alice 1 [] {0} 1 (p.hashLength 0) ∪ box alice 2 [] {0} 1 (p.samplerLength 1) ∪
    box alice 3 [] (range p.columns) (2 ^ p.a) (p.lam * p.code.blockLength)

/-- The names of all coins. -/
def names : Finset Name :=
  p.published ∪
  ((range p.K).biUnion fun j => box alice 4 [] {j} (p.buckets j) p.a ∪ box bob 7 [] {j} (p.buckets j) p.a ∪
    box alice 9 [] {j} (p.buckets j) (p.label j).length ∪
    box alice 11 [] {j} (p.buckets j) (p.depth j) ∪ box bob 11 [] {j} (p.buckets j) (p.depth j)) ∪
  (p.classes.biUnion fun y => box bob 5 y (range (p.columns / 2 ^ y.length)) 1 p.a ∪
    box bob 6 y (range (p.columns / 2 ^ y.length)) p.a (p.a + p.W) ∪
    box alice 8 y (range (p.columns / 2 ^ y.length)) 2 (p.a + 1)) ∪
  p.forks.biUnion fun y => box alice 10 y (range (p.columns / 2 ^ (y.length + 1))) 1 (2 ^ p.a) ∪
    box bob 10 y (range (p.columns / 2 ^ (y.length + 1))) 1 (2 ^ p.a)

/-- The number of coins. -/
def coinCount : ℕ :=
  p.seedLength 0 + p.q + ∑ j ∈ range p.K, p.buckets j * p.talkLength j +
    ∑ y ∈ p.classes, p.columns / 2 ^ y.length * (p.a * (p.a + p.W + 3) + 2) +
    ∑ y ∈ p.forks, p.columns / 2 ^ (y.length + 1) * (2 * 2 ^ p.a)

/-- `coinCount` counts all coins. -/
theorem card_names_le : #p.names ≤ p.coinCount := by
  have add {s t : Finset Name} {m n : ℕ} (hs : #s ≤ m) (ht : #t ≤ n) : #(s ∪ t) ≤ m + n :=
    (card_union_le s t).trans (Nat.add_le_add hs ht)
  have one {X kind y I m n} : #(box X kind y I m n) ≤ #I * (m * n) := by
    simp only [box, card_product, card_singleton, card_range, one_mul, le_rfl]
  refine add (add (add ((add (add (add one one) one) one).trans_eq ?_)
    (card_biUnion_le.trans (sum_le_sum fun j _ => (add (add (add (add one one) one) one) one).trans_eq ?_)))
    (card_biUnion_le.trans (sum_le_sum fun y _ => (add (add one one) one).trans_eq ?_)))
    (card_biUnion_le.trans (sum_le_sum fun y _ => (add one one).trans_eq ?_))
  all_goals simp only [card_singleton, card_range, seedLength, q, talkLength]; ring

variable {p} {y : List F2} {j β i : ℕ}

theorem mem_allBuckets : (y, β) ∈ p.allBuckets ↔ y ∈ p.classes ∧ β < p.columns / 2 ^ y.length := by
  have := Nat.div_le_self p.columns (2 ^ y.length)
  simp only [allBuckets, mem_filter, mem_product, mem_range]; grind

theorem mem_switches : (y, β) ∈ p.switches ↔ y ∈ p.forks ∧ β < p.columns / 2 ^ (y.length + 1) := by
  have := Nat.div_le_self p.columns (2 ^ (y.length + 1))
  simp only [switches, mem_filter, mem_product, mem_range]; grind

theorem Coin.name_mem (c : p.Coin) : c.name ∈ p.names := by
  have bucket (b : p.allBuckets) := mem_allBuckets.1 b.2
  have switch (s : p.switches) := mem_switches.1 s.2
  have bit (k : Fin p.lam) (i : Fin p.code.blockLength) := mul_add_lt k.2 i.2
  cases c <;> simp only [Coin.name, names, published, box, mem_union, mem_biUnion, mem_product, mem_singleton, mem_range] <;>
    simp [stage_lt, bucket_lt, bucket, switch, bit]
  case setting X s x => cases X <;> simp [switch, num_lt]
  case spareTurn X v n => cases X <;> simp [stage_lt, bucket_lt]
  case label => omega
  all_goals exact num_lt _

variable (p) in
/-- The coins with the values `f`. -/
def coinsOf (f : Name → F2) : p.Coins := p.assemble fun c => f c.name

/-- Uniform inputs, one for each name, give uniform coins. -/
theorem law_coinsOf {l : List Name} (all : ∀ c ∈ p.names, c ∈ l) {n : ℕ} (length : n = l.length) :
    (law fun x : Fin n → F2 => p.coinsOf fun c => pad x (placeOf l c)) = unif _ := by
  subst length
  have inside (c : p.Coin) : placeOf l c.name < l.length :=
    @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ (all _ c.name_mem)
  have injective : Function.Injective fun c => (⟨_, inside c⟩ : Fin l.length) := fun c d same => Coin.name_injective p <| by
    rw [← getElem_placeOf l (inside c), ← getElem_placeOf l (inside d)]
    exact congrArg (fun i : Fin l.length => l[i.1]) same
  have := Finite.of_injective _ injective
  simp only [coinsOf, pad_of_lt _ (inside _)]
  exact (law_comp (law_restrict injective) p.assemble).trans (law_bijective p.assemble_bijective)

variable (p) in
/-- The secrets that they give. -/
abbrev secretsFrom (f : Name → F2) : Secrets p.a := p.secretsOf (p.coinsOf f)

variable (p) in
/-- Bob's coins for one bucket. -/
def orderCoins (f : Name → F2) (y : List F2) (β : ℕ) : OrderCoins p.a p.W :=
  (fun i => f (bob, 5, y, β, 0, i), fun k i => f (bob, 6, y, β, k, i))

variable (f : Name → F2)

section
variable (hj : j < p.K) (hβ : β < p.buckets j)
include hj hβ

theorem position_eq : (p.secretsFrom f).position j β = fun i : Fin p.a => f (alice, 4, [], j, β, i) := by
  simp only [secretsOf, secrets, continued_of_mem _ _ (mem_visits.2 ⟨hj, hβ⟩)]; rfl

theorem spareTile_eq : (p.secretsFrom f).spareTile j β = fun i : Fin p.a => f (bob, 7, [], j, β, i) := by
  simp only [secretsOf, secrets, continued_of_mem _ _ (mem_visits.2 ⟨hj, hβ⟩)]; rfl

theorem spareLabel_eq (hi : i < (p.label j).length) : (p.secretsFrom f).spareLabel j β i = f (alice, 9, [], j, β, i) := by
  simp only [secretsOf, secrets, continued_of_mem _ _ (mem_visits.2 ⟨hj, hβ⟩)]; exact dite_eq_left hi

theorem spareTurn_eq (X : Party) (hi : i < p.depth j) : (p.secretsFrom f).spareTurn X j β i = f (X, 11, [], j, β, i) := by
  simp only [secretsOf, secrets, continued_of_mem _ _ (mem_visits.2 ⟨hj, hβ⟩)]; exact dite_eq_left hi

end

theorem order_eq (hy : y ∈ p.classes) (hβ : β < p.columns / 2 ^ y.length) :
    (p.secretsFrom f).order y β = (drawOrder (p.orderCoins f y β)).toEquiv := by
  simp only [secretsOf, secrets, continued_of_mem _ _ (mem_allBuckets.2 ⟨hy, hβ⟩)]; rfl

theorem label_eq (hy : y ∈ p.classes) (hβ : β < p.columns / 2 ^ y.length) (x : Point p.a) {l : ℕ} (hl : l < 2) {z : ℕ → F2}
    (same : ∀ i : Fin p.a, x i = z i) :
    (p.secretsFrom f).label y β x l = affineForm p.a (fun i => f (alice, 8, y, β, l, i)) z := by
  simp only [secretsOf, secrets, continued_of_mem _ _ (mem_allBuckets.2 ⟨hy, hβ⟩), pad_of_lt _ hl, affineForm, sum_range, ← same]
  rfl

theorem setting_eq (hy : y ∈ p.forks) (hβ : β < p.columns / 2 ^ (y.length + 1)) (X : Party) (x : Point p.a) :
    (p.secretsFrom f).setting X ((y, β), x) = f (X, 10, y, β, 0, num x) := by
  simp only [secretsOf, secrets, continued_of_mem _ _ (mem_switches.2 ⟨hy, hβ⟩)]; rfl

end ConcreteGap.Parameters
