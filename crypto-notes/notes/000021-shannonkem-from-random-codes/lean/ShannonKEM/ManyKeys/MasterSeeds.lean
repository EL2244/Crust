import ShannonKEM.Correctness.Exchange
import ShannonKEM.ManyKeys.Queries
import ShannonKEM.Statements.ManyKeys
import Shared.Probability.Birthday
import Shared.Probability.Part
/-!
# Many master seeds

The paper's Lemma 18.17. If the master seeds are distinct, the blocks that are hashed from them may be
drawn first and planted in the hash function afterwards. Keys and ciphertexts then do not depend on
the master seeds, so the attacker is unlikely to hash one that she has not been told.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Classical Params Correctness Function
variable {P : Params} {U S : ℕ}

abbrev Seeds (U : ℕ) : Type := Fin U → MasterSeed

/-- The hashes of the master seeds. -/
abbrev Blocks (U : ℕ) : Type := Fin U → Bits (Fin 1088)

/-- The keys, if KeyGen keeps its last candidate when none passes the overlap test. -/
def keysOf (H : P.Hash) (s₀ : Seeds U) (u : Fin U) : P.SecretKey := expand H (H (masterInput (s₀ u)))

theorem withKeys_eq (rest : P.Hash → Seeds U → (Fin U → P.SecretKey) → ℝ) :
    withKeys rest = (unif (Seeds U)).ex fun s₀ => (unif P.Hash).ex fun H =>
      if ∃ u, ¬ Slots.PassesOverlapTest P.overlap (keysOf H s₀ u).vectors then 0
      else rest H s₀ (keysOf H s₀) := by
  rw [withKeys, Law.ex_comm]
  refine Law.ex_congr _ fun s₀ => Law.ex_congr _ fun H => ?_
  by_cases error : ∃ u, ¬ Slots.PassesOverlapTest P.overlap (keysOf H s₀ u).vectors
  · rw [ite_eq_left error, dite_eq_right]
    obtain ⟨u, fails⟩ := error
    exact fun ok => Option.isSome_iff_ne_none.1 (ok u) ((keyGen_eq H _).trans (ite_eq_right fails))
  · have key (u) : keyGen H (s₀ u) = some (keysOf H s₀ u) :=
      (keyGen_eq H _).trans (ite_eq_left (not_exists_not.1 error u))
    rw [ite_eq_right error, dite_eq_left fun u => Option.isSome_of_eq_some (key u)]
    exact congrArg _ (funext fun u => Option.get_of_eq_some _ (key u))

theorem keyGen_rarely_fails {δ δ' : ℝ} (fits : Fits P) (rates : KeyRates P δ δ')
    (rest : P.Hash → Seeds U → (Fin U → P.SecretKey) → ℝ) (small : ∀ H s₀ sk, |rest H s₀ sk| ≤ 1) :
    |withKeys rest - (unif (Seeds U)).ex fun s₀ => (unif P.Hash).ex fun H => rest H s₀ (keysOf H s₀)| ≤
      U * (1 / 2 ^ 384) := by
  rw [withKeys_eq]
  refine Law.abs_ex_sub_le_const _ fun s₀ => ?_
  have one (u) : (unif P.Hash).pr (fun H => ¬ Slots.PassesOverlapTest P.overlap (keysOf H s₀ u).vectors)
      ≤ 1 / 2 ^ 384 := by
    refine le_of_eq_of_le ?_ rates.rejection
    rw [Law.pr_eq, Law.pr_eq]
    exact ex_keyVectors fits (s₀ u) fun e => if ¬ Slots.PassesOverlapTest P.overlap e then 1 else 0
  refine le_trans ?_ ((Law.pr_exists_le_card_mul_const _ one).trans_eq (by rw [Fintype.card_fin]))
  rw [Law.pr_eq]
  refine Law.abs_ex_sub_le _ fun H => ?_
  split_ifs
  · rw [zero_sub, abs_neg]; exact small ..
  · rw [sub_self, abs_zero]

/-! ## Planting the blocks -/

def planted (s₀ : Seeds U) (master : Blocks U) (H : P.Hash) : P.Hash :=
  extend (fun u => masterInput (s₀ u)) master H

theorem agree_planted (s₀ : Seeds U) (master : Blocks U) (H : P.Hash) (use : ℕ)
    (other : use ≠ 3 := by decide) : Agree use (planted s₀ master H) H :=
  fun q hq => extend_apply' _ _ _ (by rintro ⟨u, rfl⟩; exact other (hq ▸ useOf_masterInput _))

theorem ex_planted {s₀ : Seeds U} (distinct : Injective s₀) (φ : P.Hash → (Fin U → P.SecretKey) → ℝ) :
    (unif P.Hash).ex (fun H => φ H (keysOf H s₀)) = (unif (Blocks U)).ex fun master =>
      (unif P.Hash).ex fun H => φ (planted s₀ master H) fun u => expand H (master u) := by
  have inputs : Injective fun u => P.masterInput (s₀ u) := masterInput_injective.comp distinct
  rw [← ex_unif_comp (law_extend (Ω := Bits (Fin 1088)) inputs) fun H => φ H (keysOf H s₀),
    ex_unif_pair, Law.ex_comm]
  refine Law.ex_congr _ fun master => Law.ex_congr _ fun H =>
    congrArg (φ (planted s₀ master H)) (funext fun u => ?_)
  exact congr (expand_congr (agree_planted s₀ master H 4)) (inputs.extend_apply master H u)

/-- The same keys and ciphertexts, grown from the master seeds `s₀`. -/
def plant (s₀ : Seeds U) (master : Blocks U) (w : World P U S) : World P U S :=
  { w with masterSeed := s₀, H := planted s₀ master w.H }

variable (X : P.Implementation) (recipient : Fin S → Fin U)

theorem world_planted (real : Bool) (s₀ : Seeds U) (master : Blocks U) (H : P.Hash) (sk x random) :
    X.world recipient real (planted s₀ master H) s₀ sk x random =
      plant s₀ master (X.world recipient real H 0 sk x random) := by
  have rows := agree_planted s₀ master H 1
  have masks := agree_planted s₀ master H 2
  have coins := agree_planted s₀ master H 5
  have chain := agree_planted s₀ master H 6
  have derive := X.derive_congr (agree_planted s₀ master H 20)
  have encaps : X.encaps (planted s₀ master H) = X.encaps H := by
    unfold Implementation.encaps
    rw [derive, preKey_congr coins chain, encrypt_congr rows masks coins chain]
  unfold Implementation.world Implementation.decaps
  rw [encaps, derive, X.recover_congr rows masks coins chain, publicKey_congr rows]
  rfl

/-- Everything that is drawn, apart from the master seeds. -/
abbrev Draw (P : Params) (U S : ℕ) : Type :=
  Blocks U × P.Hash × (Fin S → P.Point) × (Fin S → Bits (Fin P.keyLength))

/-- The world before the blocks are planted. -/
def drawn (real : Bool) (ω : Draw P U S) : World P U S :=
  X.world recipient real ω.2.1 0 (fun u => expand ω.2.1 (ω.1 u)) ω.2.2.1 ω.2.2.2

/-! ## The advantage -/

theorem card_masterSeed : (Fintype.card MasterSeed : ℝ) = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

theorem pr_masterInput_le (q : Bits P.HashInput) {h : ℕ} (positive : 0 < h) :
    (unif MasterSeed).pr (masterInput · = q) ≤ 1 / 2 ^ 384 / h * h := by
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 positive.ne'), ← card_masterSeed,
    ← pr_unif_eq (invFun masterInput q)]
  exact Law.pr_mono _ fun s same => same ▸ (leftInverse_invFun masterInput_injective s).symm

/-- Two games are close if, for every good choice `s`, each is almost simulated by one of two close
games. -/
theorem abs_sub_le_of_simulation {α Ω : Type} (μ : Law α) (ν : Law Ω) {good : α → Prop}
    (G : Bool → α → ℝ) (A A' : Bool → α → Ω → Prop) {ε p : ℝ} (hε : 0 ≤ ε)
    (range : ∀ b s, G b s ∈ Set.Icc 0 1) (exact : ∀ b s, good s → G b s = ν.pr (A b s))
    (simulated : ∀ s, good s → |ν.pr (A' true s) - ν.pr (A' false s)| ≤ ε)
    (hidden : ∀ b ω, μ.pr (fun s => good s ∧ ¬ (A b s ω ↔ A' b s ω)) ≤ p) :
    |μ.ex (G true) - μ.ex (G false)| ≤ ε + 2 * p + μ.pr (¬ good ·) := by
  let wrong (b s) := ν.pr fun ω => good s ∧ ¬ (A b s ω ↔ A' b s ω)
  have rarely (b) : μ.ex (wrong b) ≤ p := (Law.ex_comm ..).trans_le (ν.ex_le_const (hidden b))
  have each (s) : |G true s - G false s| ≤
      ε + wrong true s + wrong false s + if ¬ good s then 1 else 0 := by
    by_cases hs : good s
    · have above (b) : ν.pr (A b s) ≤ ν.pr (A' b s) + wrong b s := ν.pr_le_add fun ω _ => by tauto
      have below (b) : ν.pr (A' b s) ≤ ν.pr (A b s) + wrong b s := ν.pr_le_add fun ω _ => by tauto
      have := abs_le.1 (simulated s hs)
      rw [exact _ s hs, exact _ s hs, ite_eq_right (not_not_intro hs), abs_le]
      constructor <;> linarith [above true, above false, below true, below false]
    · have nonneg (b) : 0 ≤ wrong b s := ν.pr_nonneg _
      rw [ite_eq_left hs, abs_le]
      constructor <;> linarith [nonneg true, nonneg false, (range true s).1, (range true s).2,
        (range false s).1, (range false s).2]
  have := μ.abs_ex_sub_le each
  rw [Law.ex_add, Law.ex_add, Law.ex_add, Law.ex_const, ← Law.pr_eq] at this
  linarith [rarely true, rarely false]

/-- It is enough to bound the advantage of a simulation `A'` for fixed master seeds, if it differs from
the attacker `A` about as rarely as one of `T / h` queries guesses a master seed. -/
theorem advantage_le {δ δ' ε : ℝ} {T h : ℕ} (fits : Fits P) (rates : KeyRates P δ δ') (hε : 0 ≤ ε)
    (A : World P U S → Prop) (A' : Seeds U → Blocks U → World P U S → Prop)
    (simulated : ∀ s₀, Injective s₀ →
      |(unif (Draw P U S)).pr (fun ω => A' s₀ ω.1 (drawn X recipient true ω)) -
        (unif (Draw P U S)).pr fun ω => A' s₀ ω.1 (drawn X recipient false ω)| ≤ ε)
    (hidden : ∀ master w, (unif (Seeds U)).pr
      (fun s₀ => Injective s₀ ∧ ¬ (A (plant s₀ master w) ↔ A' s₀ master w)) ≤
        U * (1 / 2 ^ 384 / h * T)) :
    X.manyKeyAdvantage recipient A ≤ ε + ManyKeyLevel.seedTerm U T h := by
  let rest (real H s₀ sk) : ℝ := (unif (Fin S → P.Point)).ex fun x =>
    (unif (Fin S → Bits (Fin P.keyLength))).pr fun random => A (X.world recipient real H s₀ sk x random)
  have range (real H s₀ sk) : rest real H s₀ sk ∈ Set.Icc 0 1 :=
    ⟨Law.const_le_ex _ fun _ => Law.pr_nonneg .., Law.ex_le_const _ fun _ => Law.pr_le_one ..⟩
  have errors (real) := abs_le.1 <| keyGen_rarely_fails fits rates (rest real) fun H s₀ sk =>
    (abs_of_nonneg (range real H s₀ sk).1).trans_le (range real H s₀ sk).2
  have main := abs_le.1 <| abs_sub_le_of_simulation (unif (Seeds U)) (unif (Draw P U S))
    (fun real s₀ => (unif P.Hash).ex fun H => rest real H s₀ (keysOf H s₀))
    (fun real s₀ ω => A (plant s₀ ω.1 (drawn X recipient real ω)))
    (fun real s₀ ω => A' s₀ ω.1 (drawn X recipient real ω)) hε
    (fun _ _ => ⟨Law.const_le_ex _ fun _ => (range ..).1, Law.ex_le_const _ fun _ => (range ..).2⟩)
    (fun real s₀ distinct => by
      rw [ex_planted distinct fun H => rest real H s₀]
      simp only [rest, world_planted, pr_unif_prod, drawn])
    simulated fun _ ω => hidden ω.1 _
  have collision := pr_not_injective (ι := Fin U) (α := MasterSeed)
  rw [Fintype.card_fin, card_masterSeed] at collision
  have sum (N : ℝ) : U * (U + 2 * T / h + 2) / N = U ^ 2 / N + 2 * (U * (1 / N / h * T)) +
    2 * (U * (1 / N)) := by ring
  change |withKeys (rest true) - withKeys (rest false)| ≤ _
  rw [ManyKeyLevel.seedTerm, sum, abs_le]
  clear hidden
  generalize (2 : ℝ) ^ 384 = N at *
  constructor <;> linarith [errors true, errors false]

end ShannonKEM.KEM.ManyKeys
