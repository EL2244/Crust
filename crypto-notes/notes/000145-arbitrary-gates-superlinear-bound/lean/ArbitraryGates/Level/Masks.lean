import ArbitraryGates.Level.NearlyUniform

/-! # Masks that both ends of a move know

Every position draws a long mask, and the position whose word is bound for it learns that mask too. This takes much less
than moving the masks: the short seeds travel through the butterfly network, and the few exceptional masks by a sparse
send-receive.

The paper generates masks by arithmetic in a large field. Our seeds are shorter than an address within a group, so each
group simply looks them up in a table. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {T A ω Seed : Type} [Fintype T] [Strings A] [Fintype A] [Strings ω] [Strings Seed]
  {Routable : Labels T A → Prop} {generator : Seed → ω} {E c c' h r w u y : ℕ}

/-- At the cost `c`, each position can read the word at its destination. Labels that are not routable are rejected. -/
def ReadsAtGoal (O : Oracle) (Routable : Labels T A → Prop) (ω : Type) [Strings ω] (c : ℕ) : Prop :=
  Solves O 1 (fun x : Labelled T A ω => Routable x.1) (fun x z => Routable x.1 ∧ z = x.2 ∘ goal x.1) c

/-- The three tools that deliver masks, each at the cost `u` for a position. -/
structure MaskTools (O : Oracle) (Routable : Labels T A → Prop) (generator : Seed → ω) (r w h u : ℕ) : Prop where
  butterfly : ReadsAtGoal O Routable (Bool × Seed) (Fintype.card (T × A) * u)
  table : Solves O 1 (fun _ => True) (fun (x : T × A → Seed) z => z = generator ∘ x) (Fintype.card (T × A) * u)
  few : SendsFew O T r w h (Fintype.card (T × A) * u)
  addresses : len A ≤ r
  words : len ω ≤ w
  seeds : len Seed ≤ w
  price : w < u

/-- Every position learns the mask that was picked for it, and the one that was picked for its destination. -/
theorem MaskTools.both_ends [Nonempty T] (tools : MaskTools O Routable generator r w h u)
    (permutes : ∀ a, Routable a → Bijective (goal a)) :
    Solves O 1 (fun x : Labelled T A (Bool × Seed × ω) => Routable x.1 ∧ flagged x.2 ≤ h)
      (fun x z => Routable x.1 ∧ z = (pick generator ∘ x.2, pick generator ∘ x.2 ∘ goal x.1))
      (120 * (Fintype.card (T × A) * u)) := by
  obtain ⟨butterfly, table, few, addresses, words, _, _⟩ := tools
  have room : Fintype.card A ≤ 2 ^ r := (card_strings A).trans_le (two_pow_le addresses)
  -- Read the flag and the seed at the destination, and expand both seeds.
  have read := Solves.start (α := Labelled T A (Bool × Seed × ω)) (s := 0) butterfly fun (a, choice) =>
    (a, fun i => ((choice i).1, (choice i).2.1))
  have own := read.also (s := 0) table fun ((_, choice), _) i => (choice i).2.1
  have theirs := own.also (s := 0) table fun (_, remote, _) i => (remote i).2
  -- An exception offers its mask under its address, and the position that is bound for it asks for this address.
  have exceptions := theirs.also (s := 0) (few A A A ω room room addresses words) fun ((a, choice), (remote, _), _) =>
    (fun i => ((choice i).1, i.2, (choice i).2.2), fun i => ((remote i).1, a i))
  refine exceptions.output (fun ((_, choice), ((remote, own), theirs), long) =>
    (fun i => if (choice i).1 then (choice i).2.2 else own i, fun i => if (remote i).1 then (long i).2 else theirs i))
    ?sound ?total
  case sound =>
    rintro ⟨a, choice⟩ ⟨⟨⟨_, _⟩, _⟩, long⟩
    dsimp only
    rintro ⟨⟨⟨⟨routable, rfl⟩, rfl⟩, rfl⟩, received⟩
    refine ⟨routable, Prod.ext rfl (funext fun i => ite_congr rfl (fun flag => ?_) fun _ => rfl)⟩
    replace received := received i flag
    unfold Receives at received
    split_ifs at received
    · obtain ⟨j, sent⟩ := received
      obtain ⟨-, rfl, word⟩ := by simpa only [Prod.mk.injEq] using sent
      exact word.symm
    · exact (received (a i) (choice (i.1, a i)).2.2 (Prod.ext flag rfl)).elim
  case total =>
    -- The labels are a permutation, so there are as many receivers as senders.
    rintro ⟨a, choice⟩ ⟨routable, few⟩
    refine ⟨by simpa using routable, ?_⟩
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨⟨-, rfl⟩, -⟩, -⟩
    exact ⟨few, (card_equiv (.ofBijective _ (permutes a routable)) (by simp)).trans_le few⟩

variable [DecidableEq T] [DecidableEq A] [Fintype ω] {weight : (T × A → ω) → ℝ}

/-- Draw masks `Δ` with the given weights, and also give each position the mask of its destination. -/
def masks (Routable : Labels T A → Prop) (weight : (T × A → ω) → ℝ) (a : Labels T A)
    (z : (T × A → ω) × (T × A → ω)) : ℝ :=
  ∑ Δ, weight Δ * 𝟙[Routable a ∧ z = (Δ, Δ ∘ goal a)]

omit [Strings A] [Strings ω] in
theorem sum_masks_mul (a : Labels T A) (f : (T × A → ω) × (T × A → ω) → ℝ) :
    ∑ z, masks Routable weight a z * f z = 𝟙[Routable a] * ∑ Δ, weight Δ * f (Δ, Δ ∘ goal a) := by
  simp only [masks, sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun Δ _ => by simp only [ind_and, mul_assoc, ← mul_sum, sum_ind_eq]; ring

variable [AddCommGroup ω] [LinearBits ω]

theorem NearlyUniform.normLE_masks (h : NearlyUniform E weight) :
    NormLE (masks Routable weight) (2 ^ (2 * Fintype.card (T × A))) :=
  h.normLE fun _ => .of_unique fun _ _ _ h h' => h.2.trans h'.2.symm

/-- Nearly uniform masks can be drawn and delivered at the cost `c`. -/
def DeliversMasks (O : Oracle) (E : ℕ) (Routable : Labels T A → Prop) (ω : Type) [Strings ω] [Fintype ω]
    [AddCommGroup ω] [LinearBits ω] (c : ℕ) : Prop :=
  ∃ weight : (T × A → ω) → ℝ, NearlyUniform E weight ∧ Runs O 1 (masks Routable weight) c

theorem DeliversMasks.le (h : DeliversMasks O E Routable ω c) (le : c ≤ c' := by cost) :
    DeliversMasks O E Routable ω c' := h.imp fun _ h => ⟨h.1, h.2.le le⟩

/-- The masks come from a generator of small bias, with `h` truly random exceptions. -/
theorem MaskTools.delivers [Nonempty T] [Fintype Seed] (tools : MaskTools O Routable generator r w h u)
    (permutes : ∀ a, Routable a → Bijective (goal a)) (bias : SmallBias generator (1 / 2 ^ y))
    (enough : E + Fintype.card (T × A) ≤ y * h) (guesses : O.guessPrice ≤ u) :
    DeliversMasks O E Routable ω (200 * (Fintype.card (T × A) * u)) := by
  obtain ⟨F, runs, value⟩ := (tools.both_ends permutes).exists_runs _ fun _ _ h => h
  have draws := runs.pseudorandom h generator (fun a Δ z => 𝟙[Routable a ∧ z = (Δ, Δ ∘ goal a)])
    fun a choice z few => value (a, choice) (fun routable => ⟨routable, few⟩) z
  exact ⟨_, bias.nearlyUniform enough, draws.le (by cost [tools.words, tools.seeds, tools.price])⟩

end ArbitraryGates
