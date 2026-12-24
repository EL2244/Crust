import SixRounds.Rounds.Ciphers
import SixRounds.Rounds.Five
import SixRounds.Simulators.Efficient
import SixRounds.Six.Simulator
import SixRounds.Six.Wait
import SixRounds.Birthday.Bounds
import SixRounds.Machines.Dictionaries
import Shared.Cryptography.Definitions.Feistel
import Shared.Cryptography.Ideal.Indifferentiability

/-!
# The definitions mean what they should

The constructions are ciphers, and they are the ones of the paper. A program keeps to its budget, and an efficient one to
polynomial time. Nothing is lost by taking distinguishers to be deterministic. A machine does only a bounded amount of work in a
step. Indifferentiability is not satisfied trivially: five Feistel rounds fail it, and so does Even–Mansour when two keys share
their inner round keys. The hypotheses of the main steps can be met.
-/

noncomputable section
namespace SixRounds
open Cryptography

variable {K W : Type} {r : ℕ}

private theorem isCipher_of_eq {X : Type} {f : K × Bool × X → X} {E : K → Equiv.Perm X} (h : f = oracleOf E) :
    ∃ E : K → Equiv.Perm X, ∀ k x, f (k, true, x) = E k x ∧ f (k, false, x) = (E k).symm x :=
  h ▸ ⟨E, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem foldl_of_recurrence {X : Type} {g : X → Fin r → X} (y : ℕ → X) (h : ∀ i : Fin r, y (i + 1) = g (y i) i) :
    Fin.foldl r g (y 0) = y r := by
  induction r with
  | zero => exact Fin.foldl_zero _ _
  | succ r ih =>
    rw [Fin.foldl_succ_last, ih (g := fun x i => g x i.castSucc) fun i => h i.castSucc]
    exact (h (Fin.last r)).symm

/-- The Feistel network is a cipher: for every key, decryption is the inverse of encryption. -/
theorem feistel_isCipher [AddGroup W] (F : Fin r × K × W → W) :
    ∃ E : K → Equiv.Perm (W × W), ∀ k x, feistel F (k, true, x) = E k x ∧ feistel F (k, false, x) = (E k).symm x :=
  isCipher_of_eq (feistel_eq_oracleOf F)

/-- It maps `(x₀, x₁)` to `(x_r, x_{r+1})`, where `x_{i+1} = x_{i-1} + F_i(k, x_i)`. The paper counts the rounds from 1. -/
theorem feistel_recurrence [AddGroup W] (F : Fin r × K × W → W) (k : K) (x : ℕ → W)
    (h : ∀ i : Fin r, x (i + 2) = x i + F (i, k, x (i + 1))) : feistel F (k, true, x 0, x 1) = (x r, x (r + 1)) :=
  foldl_of_recurrence (fun i => (x i, x (i + 1))) fun i => Prod.ext rfl (h i)

/-- In an abelian group, and under a fixed key, it is the Feistel network of the shared library. -/
theorem feistel_eq_shared [AddCommGroup W] (F : Fin r × K × W → W) (k : K) (x : W × W) :
    feistel F (k, true, x) = Cryptography.feistel (fun i y => F (i, k, y)) x := by
  induction r generalizing x with
  | zero => exact Fin.foldl_zero _ _
  | succ r ih => exact (Fin.foldl_succ _ _).trans (ih (fun z => F (z.1.succ, z.2)) _)

/-- A group gives quasigroup operations, and with these the network is the Feistel network. -/
theorem quasiFeistel_add [AddGroup W] :
    (quasiFeistel (fun _ y => Equiv.addRight y) : (Fin r × K × W → W) → _) = feistel ∧
      ∀ x : W, Function.Bijective fun y => Equiv.addRight y x := by
  refine ⟨funext fun F => funext fun ⟨k, b, x⟩ => ?_, fun x => (Equiv.addLeft x).bijective⟩
  cases b <;> simp [quasiFeistel, feistel, sub_eq_add_neg]

/-- With any operations the network is a cipher. -/
theorem quasiFeistel_isCipher (op : Fin r × K × W → W → Equiv.Perm W) (F : Fin r × K × W → W) :
    ∃ E : K → Equiv.Perm (W × W), ∀ k x,
      quasiFeistel op F (k, true, x) = E k x ∧ quasiFeistel op F (k, false, x) = (E k).symm x :=
  let round (k : K) (i : Fin r) : Equiv.Perm (W × W) :=
    ⟨fun x => (x.2, op (i, k, x.2) (F (i, k, x.2)) x.1), fun y => ((op (i, k, y.1) (F (i, k, y.1))).symm y.2, y.1),
      fun x => by simp, fun y => by simp⟩
  ⟨fun k => inTurn (round k), fun k x => ⟨(inTurn_apply (round k) x).symm, (inTurn_symm_apply (round k) x).symm⟩⟩

/-- The Even–Mansour construction is a cipher whenever its primitives are permutations. -/
theorem evenMansour_isCipher [AddGroup W] [Finite W] (γ : Fin (r + 1) → K → W) {P : Fin r × Bool × W → W}
    (h : P ∈ (idealCipher (Fin r) W).support) :
    ∃ E : K → Equiv.Perm W, ∀ k x, evenMansour γ P (k, true, x) = E k x ∧ evenMansour γ P (k, false, x) = (E k).symm x := by
  obtain ⟨P, rfl⟩ := mem_support_law.1 h
  exact isCipher_of_eq (evenMansour_eq_oracleOf γ P)

/-- It maps `y₀` to `y_r + γ_r(k)`, where `y_i = P_i(y_{i-1} + γ_{i-1}(k))`. -/
theorem evenMansour_recurrence [AddGroup W] (γ : Fin (r + 1) → K → W) (P : Fin r × Bool × W → W) (k : K) (y : ℕ → W)
    (h : ∀ i : Fin r, y (i + 1) = P (i, true, y i + γ i.castSucc k)) :
    evenMansour γ P (k, true, y 0) = y r + γ (Fin.last r) k :=
  congrArg (· + _) (foldl_of_recurrence y h)

/-- A program never asks more queries than its budget allows. -/
theorem program_keeps_budget {Q R X Y α : Type} (σ : Program Q R X Y) (f : X → Y) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α)
    (s : σ.simulator.State) : σ.simulator.queries f D s ≤ σ.budget := σ.queries_le f D s

open Complexity in
/-- An efficient program takes polynomial time in the whole interaction, as in Theorem 9.3(a). It makes at most one move for each
of its own queries and two for each query that it receives, and each move takes time polynomial in the parameters alone. -/
theorem program_keeps_time {r : Params → ℕ} (hr : PolyTime r) {σ : ∀ p : Params, FeistelProgram (r p) p.κ p.n}
    (h : Program.IsEfficient σ) :
    ∃ (ask answer : TuringMachine) (c : ℕ), ∀ p : Params, letI T := (p.n + p.κ + p.q + p.r + p.t + 2) ^ c
      (σ p).coins ≤ T ∧ (σ p).budget ≤ T ∧ ∀ view : Str (σ p).coins × List _ × List _,
        view.2.1.length ≤ p.q → view.2.2.length ≤ (σ p).budget →
        ask.Outputs (encode (p, view)) (encode ((σ p).ask view)) T ∧
          answer.Outputs (encode (p, view)) (encode ((σ p).answer view)) T := by
  obtain ⟨⟨ask, c, hask⟩, answer, d, hanswer⟩ := And.intro h.ask h.answer
  have hr := hr.ptime
  have coins := h.coins.ptime
  have budget := h.budget.ptime
  have hq : PTime enc fun p : Params => p.q := by ptime
  obtain ⟨b, hb, short⟩ := (SmallIf.of_bounded (e := enc) (β := fun p => Str (σ p).coins) (P := fun _ _ => True) (by ptime)).prod
    ((SmallIf.length_le (β := fun p : Params => Fin (r p) × Str p.κ × Str p.n) hq.pbound (by ptime)).prod
      (SmallIf.length_le (β := fun p : Params => (Str p.κ × Bool × (Str p.n × Str p.n)) × (Str p.n × Str p.n))
        budget.pbound (by ptime)))
  obtain ⟨k, hk⟩ := (coins.pbound.add budget.pbound).add ((((PBound.size (e := enc)).add hb).add (.const 2)).pow (c + d))
  refine ⟨ask, answer, 4 * k, fun p => ?_⟩
  have total := hk p
  beta_reduce at total
  have size : (enc p).size + 1 ≤ (p.n + p.κ + p.q + p.r + p.t + 2) ^ 4 := by
    have : (enc p).size = 2 * (p.n + p.κ + p.q + p.r + p.t) + 9 := by
      change (enc p.n).size + ((enc p.κ).size + ((enc p.q).size + ((enc p.r).size + (enc p.t).size + 1) + 1) + 1) + 1 = _
      simp only [size_enc_nat]
      omega
    rw [this]
    generalize p.n + p.κ + p.q + p.r + p.t = s
    ring_nf
    omega
  replace total := total.trans ((Nat.pow_le_pow_left size k).trans_eq (pow_mul ..).symm)
  refine ⟨by omega, by omega, fun view few stored => ?_⟩
  have length : codeLength (⟨p, view⟩ : Σ p, _) + 1 ≤ (enc p).size + b p + 2 := by
    have := short p view ⟨trivial, few, stored⟩
    rw [codeLength_eq]
    change (enc p).size + (enc view).size + 1 + 1 ≤ _
    omega
  have time {a} (le : a ≤ c + d) := (Nat.pow_le_pow_left length a).trans
    ((Nat.pow_le_pow_right (by omega) le).trans ((Nat.le_add_left ..).trans total))
  exact ⟨(hask ⟨p, view⟩).mono (time (by omega)), (hanswer ⟨p, view⟩).mono (time (by omega))⟩

/-- `Simulates` is the library's `Indifferentiable` with the simulator named. -/
theorem indifferentiable_iff {Q R X : Type} [Finite K] [Finite X] (C : (Q → R) → K × Bool × X → X) (primitive : Law (Q → R))
    (q qS : ℕ) (ε : ℝ) :
    Indifferentiable C primitive (idealCipher K X) q qS ε ↔ ∃ S, Simulates S C primitive q qS ε := Iff.rfl

/-- The bound on the advantage holds for probabilistic distinguishers too, as in the paper's Definition 9.1. -/
theorem coins_do_not_help {Q R X : Type} [Finite K] [Finite X] {S : Simulator Q R (K × Bool × X) X} {C primitive} {q qS : ℕ}
    {ε : ℝ} (h : Simulates S C primitive q qS ε) (μ : Law (QueryAlg (K × Bool × X ⊕ Q) (X ⊕ R) Bool))
    (few : ∀ D ∈ μ.support, D.AtMost q) :
    |(μ.ex fun D => primitive.pr fun p => D.run (Sum.map (C p) p) = true) -
      μ.ex fun D => (idealCipher K X).ex fun E => S.init.pr fun s => S.run E D s = true| ≤ ε := by
  rw [← Law.ex_sub]
  exact (μ.abs_ex_le _).trans (μ.ex_le_const_support fun D hD => (h D (few D hD)).2)

/-! ## Constructions that fail -/

/-- Five rounds do not meet the bounds that hold for six, for twelve queries and words of 265 bits or more. -/
theorem five_rounds_miss_the_bounds (κ n : ℕ) (long : 265 ≤ n) :
    ¬Indifferentiable feistel (randomOracle (Fin 5 × Str κ × Str n) _) (idealCipher _ _)
      12 (2 ^ 37 * 12 ^ 8) (2 ^ 39 * 12 ^ 8 / 2 ^ n) := by
  rintro ⟨S, h⟩
  obtain ⟨twelve, wins⟩ := five_rounds_fail 5 le_rfl κ n
  obtain ⟨queries, advantage⟩ := h _ twelve
  have bound := (wins S _ queries).trans advantage
  have words : (2 ^ 200 * 2 ^ 65 : ℝ) ≤ 2 ^ n := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two long
  rw [sub_le_iff_le_add, ← add_div, one_le_div (by positivity)] at bound
  exact absurd (words.trans bound) (by norm_num)

/-- Nor do they meet the bounds that hold for ten, for twelve queries and words of 128 bits. -/
theorem five_rounds_miss_the_birthday_bounds (κ : ℕ) :
    ¬Indifferentiable feistel (randomOracle (Fin 5 × Str κ × Str 128) _) (idealCipher _ _)
      12 ((12 * 8 + 1) * 12) (tenRoundBound (2 ^ 128) 12 8) := by
  rintro ⟨S, h⟩
  obtain ⟨twelve, wins⟩ := five_rounds_fail 5 le_rfl κ 128
  obtain ⟨queries, advantage⟩ := h _ twelve
  exact absurd ((wins S _ queries).trans advantage) (by norm_num [tenRoundBound, Nat.factorial])

/-- If two keys have the same inner round keys, as they do for one round, then two cipher queries tell the Even–Mansour cipher
from an ideal one, whatever the simulator does. -/
theorem evenMansour_needs_inner_keys [Finite K] [Finite W] [AddGroup W] (γ : Fin (r + 2) → K → W) {k k' : K} (ne : k ≠ k')
    (same : ∀ i, i ≠ 0 → i ≠ Fin.last _ → γ i k = γ i k') {qS : ℕ} {ε : ℝ}
    (h : Indifferentiable (evenMansour γ) (idealCipher (Fin (r + 1)) W) (idealCipher K W) 2 qS ε) : 1 - 1 / Nat.card W ≤ ε := by
  classical
  have := Fintype.ofFinite W
  let D : QueryAlg (K × Bool × W) W Bool := .ask (k, true, -γ 0 k) fun y => .ask (k', true, -γ 0 k') fun y' =>
    .ret (y - γ (Fin.last _) k - (y' - γ (Fin.last _) k') = 0)
  have real : ((idealCipher (Fin (r + 1)) W).map (evenMansour γ)).pr (D.run · = true) = 1 := by
    refine (Law.pr_congr (idealCipher (Fin (r + 1)) W) (F := fun _ => True) fun P => ?_).trans (Law.pr_true _)
    have inner (i : Fin r) : γ i.castSucc.succ k = γ i.castSucc.succ k' :=
      same _ (Fin.succ_ne_zero _) (Fin.castSucc_lt_last i.succ).ne
    simp [D, evenMansour, Fin.foldl_succ, inner]
  have ideal : (idealCipher K W).pr (D.run · = true) = 1 / Nat.card W := by
    have uniform : (law fun E : K → Equiv.Perm W =>
        E k (-γ 0 k) - γ (Fin.last _) k - (E k' (-γ 0 k') - γ (Fin.last _) k')) = unif W := by
      refine law_eq_unif_of_symm fun a b => ⟨Equiv.mulLeft (Pi.mulSingle k (Equiv.addLeft (a - b))), fun E => ?_⟩
      simp [ne.symm, sub_eq_add_neg, add_assoc, neg_add_eq_zero, eq_comm (a := b)]
    rw [Nat.card_eq_fintype_card, ← pr_eq_of_unif uniform 0]
    simp [D, idealCipher, pr_law, bothWays]
  have := h.queryIndist D (by simp [D, QueryAlg.AtMost])
  rw [QueryAlg.advantage, real, ideal] at this
  exact (le_abs_self _).trans this

/-! ## Machines -/

/-- Every finite set of keys, finite group and key schedule make an alphabet, provided that there is a key. -/
theorem exists_alphabet [Finite K] [Nonempty K] [Finite W] [AddGroup W] (γ : ℕ → K → W) :
    ∃ (_ : LinearOrder K) (_ : LinearOrder W) (δ : ℕ → W → K), letI A := Alphabet.mk K W γ δ
      ∀ i, Function.Injective (γ i) → ∀ k, A.keyOf i (A.roundKey i k) = k :=
  have ⟨keys, _⟩ := exists_wellFoundedLT K
  have ⟨words, _⟩ := exists_wellFoundedLT W
  ⟨keys, words, fun i => Function.invFun (γ i), fun _ => Function.leftInverse_invFun⟩

/-- A search returns only a record of the dictionary, and fails only if there is none. -/
theorem search_succeeds {a : Shape} (h : a.IsRecord) {A : Alphabet} (D : Finset (a.Data A)) :
    (∀ x, h.least D = some x → x ∈ D) ∧ (h.least D = none → D = ∅) :=
  letI := a.order A h
  ⟨fun _ => Finset.mem_of_min, Finset.min_eq_top.1⟩

/-- No counter in the data exceeds `n`, and no dictionary has more than `n` records. -/
def Shape.HoldsAtMost (A : Alphabet) (n : ℕ) : ∀ a : Shape, a.Data A → Prop
  | a ⊗ b, x => a.HoldsAtMost A n x.1 ∧ b.HoldsAtMost A n x.2
  | option a, x => ∀ y, x = some y → a.HoldsAtMost A n y
  | dictionary a, D => D.card ≤ n ∧ ∀ x ∈ D, a.HoldsAtMost A n x
  | number, m => m ≤ n
  | bit, _ | key, _ | word, _ | tape, _ => True

/-- An operation enlarges the counters and the dictionaries by at most a constant, however large the group is. -/
theorem operation_does_little {a b f} (h : IsOperation a b f) :
    ∃ c, ∀ A n x, a.HoldsAtMost A n x → b.HoldsAtMost A (n + c) (f A x) := by
  classical
  have mono {A m n} (le : m ≤ n) (a : Shape) : ∀ x, a.HoldsAtMost A m x → a.HoldsAtMost A n x := by
    induction a with
    | pair a b ha hb => exact fun _ => And.imp (ha _) (hb _)
    | option a ih => exact fun _ h y e => ih y (h y e)
    | dictionary a ih => exact fun _ ⟨few, h⟩ => ⟨few.trans le, fun x hx => ih x (h x hx)⟩
    | number => exact fun _ => le.trans'
    | _ => exact fun _ => id
  induction h with
  | id => exact ⟨0, fun _ _ _ => id⟩
  | fst => exact ⟨0, fun _ _ _ => And.left⟩
  | snd => exact ⟨0, fun _ _ _ => And.right⟩
  | comp _ _ hf hg =>
    obtain ⟨⟨c, hf⟩, d, hg⟩ := And.intro hf hg
    exact ⟨c + d, fun A n x h => add_assoc n c d ▸ hg A _ _ (hf A n x h)⟩
  | both _ _ hf hg =>
    obtain ⟨⟨c, hf⟩, d, hg⟩ := And.intro hf hg
    exact ⟨c + d, fun A n x h => ⟨mono (by omega) _ _ (hf A n x h), mono (by omega) _ _ (hg A n x h)⟩⟩
  | elim _ _ hf hg =>
    obtain ⟨⟨c, hf⟩, d, hg⟩ := And.intro hf hg
    refine ⟨c + d, ?_⟩
    rintro A n ⟨x, _ | y⟩ h
    exacts [mono (by omega) _ _ (hf A n x h.1), mono (by omega) _ _ (hg A n (x, y) ⟨h.1, h.2 y rfl⟩)]
  | nothing => exact ⟨0, fun _ _ _ _ _ => nofun⟩
  | just => exact ⟨0, fun _ _ _ h _ e => Option.some.inj e ▸ h⟩
  | select => exact ⟨0, by rintro A n ⟨_ | _, x⟩ h; exacts [h.2.2, h.2.1]⟩
  | constant c => exact ⟨c, fun _ _ _ _ => Nat.le_add_left ..⟩
  | increment c => exact ⟨c, fun _ _ _ h => Nat.add_le_add_right h c⟩
  | minus => exact ⟨0, fun _ _ _ h => (Nat.sub_le ..).trans h.1⟩
  | draw => exact ⟨0, fun _ _ _ _ => ⟨fun _ _ => trivial, trivial⟩⟩
  | empty => exact ⟨0, fun _ _ _ _ => ⟨Nat.zero_le _, nofun⟩⟩
  | store =>
    exact ⟨1, fun _ n x ⟨⟨few, old⟩, new⟩ => ⟨(Finset.card_insert_le ..).trans (Nat.succ_le_succ few),
      fun y mem => mono n.le_succ _ _ ((Finset.forall_mem_insert ..).2 ⟨new, old⟩ y mem)⟩⟩
  | delete =>
    exact ⟨0, fun _ _ _ ⟨⟨few, h⟩, _⟩ => ⟨Finset.card_erase_le.trans few, fun y mem => h y (Finset.mem_of_mem_erase mem)⟩⟩
  | minimum record => exact ⟨0, fun _ _ D h y found => h.2 y ((search_succeeds record D).1 y found)⟩
  | search record =>
    refine ⟨0, fun _ _ (D, x) h y found => ?_⟩
    obtain ⟨z, mem, rfl⟩ := Finset.mem_image.1 ((search_succeeds record.2 _).1 y found)
    exact (h.1.2 z (Finset.mem_of_mem_filter z mem)).2
  | _ => exact ⟨0, fun _ _ _ _ => trivial⟩

/-- The time of a machine is counted over the whole interaction, and every cipher query takes a step. -/
theorem machine_keeps_time {tag block : Shape} (M : Machine tag block) (A : Alphabet) {α : Type} (q qS time : ℕ) (E)
    (D : QueryAlg _ _ α) (s : ℕ × M.memory.Data A) : (M.simulator A r q qS time).queries E D s ≤ s.1 := by
  have spent (time s) : ((M.work A time s).asked E).length + ((M.work A time s).run E).2.1 ≤ time := by
    induction time generalizing s with
    | zero => exact le_rfl
    | succ time ih =>
      rw [Machine.work]
      split
      exacts [by simp, (ih _).trans time.le_succ, (Nat.succ_add ..).trans_le (Nat.succ_le_succ (ih _))]
  induction D generalizing s with
  | ret _ => exact Nat.zero_le _
  | ask z D ih =>
    cases z
    exacts [ih _ _, (Nat.add_le_add_left (ih _ _) _).trans (spent _ _)]

/-- A machine gains nothing from running out of time. Every answer takes a step, so a round query that is repeated once more
than the machine has steps gives it away. -/
theorem machine_needs_time (M : Machine .key (.word ⊗ .word)) (A : Alphabet) (k : A.Key) {q qS time : ℕ} {ε : ℝ}
    (h : Simulates (M.simulator A (r + 1) q qS time) feistel (randomOracle _ _) (time + 1) qS ε) :
    1 - 1 / Nat.card A.Word ≤ ε := by
  classical
  have := Fintype.ofFinite A.Word
  let z : Fin (r + 1) × A.Key × A.Word := (0, k, 0)
  let D (m : ℕ) : QueryAlg (A.Key × Bool × (A.Word × A.Word) ⊕ _) ((A.Word × A.Word) ⊕ A.Word) Bool :=
    m.rec (.ask (.inr z) fun y => .ret (y = .inr 0)) fun _ D => .ask (.inr z) fun _ => D
  have few (m) : (D m).AtMost (m + 1) := by
    induction m with
    | zero => exact fun _ => trivial
    | succ m ih => exact fun _ => ih
  have real (m F) : (D m).run (Sum.map (feistel F) F) = decide (F z = 0) := by
    induction m with
    | zero => simp [D]
    | succ m ih => exact ih
  have spent (E left s) : ((M.work A left s).run E).2.1 ≤ left - 1 := by
    induction left generalizing s with
    | zero => exact le_rfl
    | succ left ih =>
      rw [Machine.work]
      split
      exacts [le_rfl, (ih _).trans (by omega), (ih _).trans (by omega)]
  have ideal (E m) (s : ℕ × M.memory.Data A) (le : s.1 ≤ m) : (M.simulator A (r + 1) q qS time).run E (D m) s = true := by
    induction m generalizing s with
    | zero =>
      obtain ⟨_, s⟩ := s
      obtain rfl := Nat.le_zero.1 le
      simp [D, Machine.simulator, Simulator.run, Machine.work]
    | succ m ih => exact ih _ ((spent ..).trans (by omega))
  have bound := (h (D time) (few time)).2
  have uniform := pr_eq_of_unif (law_of_surjective (Pi.evalAddMonoidHom (fun _ => A.Word) z) fun y => ⟨fun _ => y, rfl⟩) 0
  refine le_trans (le_of_eq ?_) ((neg_le_abs _).trans bound)
  rw [neg_sub, Nat.card_eq_fintype_card, ← uniform]
  congr 1
  · have sure (E ρ) : _ := ideal E time (time, ρ) le_rfl
    refine ((Law.ex_const _ 1).symm.trans (Law.ex_congr _ fun E => ?_))
    simp only [Machine.simulator, pr_law] at sure ⊢
    simp [sure]
  · simp [real]

/-! ## The limits on the loops of the six-round simulator -/

section
open Six
variable [AddCommGroup W] [DecidableEq K] [DecidableEq W] {M : ℕ}

/-- An attempt has applied the closure rules as often as the table has room, so one more turn changes nothing. -/
theorem attempt_is_finished (T : Table K W) (found : List (Equation K W)) (z : Point K W) :
    grow (attempt M T found z) = attempt M T found z := by
  have step (T : Table K (Formal W M)) : grow T = T ∨ T.length < M ∧ (grow T).length = T.length + 1 := by
    unfold grow
    cases (required T).find? fun p => ¬ Defined T p with
    | none => exact .inl rfl
    | some p =>
      simp only [Option.map_some, Option.getD_some, put]
      split_ifs with h
      exacts [.inl rfl, .inr ⟨by omega, by simp⟩]
  have turns (T : Table K (Formal W M)) (i) : grow (grow^[i] T) = grow^[i] T ∨ i ≤ (grow^[i] T).length := by
    induction i with
    | zero => exact .inr (Nat.zero_le _)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain same | more := step (grow^[i] T)
      · exact .inl (by rw [same, same])
      · exact ih.imp (fun same => by rw [same, same]) fun _ => by omega
  exact (turns _ M).elim id fun full => (step _).resolve_right fun h => absurd h.1 (not_lt.2 full)

/-- Every turn of the schedule removes an equation, so more turns than equations change nothing. -/
theorem schedule_is_finished (gauss) {m : ℕ} {es : List (Equation K (Formal W M))} (enough : es.length ≤ m) :
    schedule gauss (m + 1) es = schedule gauss m es := by
  induction m generalizing es with
  | zero => obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 enough); rfl
  | succ m ih =>
    rw [schedule, schedule]
    split
    · rfl
    · rename_i e found
      have shorter : (others e es).length < es.length :=
        List.length_filter_lt_length_iff_exists.2 ⟨e, List.mem_of_find?_eq_some found, by simp⟩
      rw [ih (Nat.le_of_lt_succ (shorter.trans_le enough))]

end

/-! ## The hypotheses of the main steps -/

open Six Complexity in
/-- The hypotheses of `some_chain_can_wait` hold for one encryption whose six values are independent and sampled in turn. -/
theorem exists_configuration : ∃ (F : Point Unit (Str 6) → Str 6) (Ω : Set _) (shift time : _) (𝒵 : Set _),
    Configuration F ∅ ∅ Ω shift time ∧ Unqueried F ∅ Ω 𝒵 ∧ 𝒵.Finite ∧ 𝒵.Nonempty := by
  let F (p : Point Unit (Str 6)) : Str 6 := Pi.single p.1 1
  let Z : Side Unit (Str 6) := ⟨true, (), 0, 0⟩
  let at_ (i : Fin 6) : Point Unit (Str 6) := Z.point F (i + 1)
  have round (i : Fin 6) : (at_ i).1 = i := by revert i; decide
  have before (i j : Fin 6) (h : j ≤ i) : (at_ j).input i = 0 := by revert i j; decide
  have lies : Z.LiesIn F (Set.range at_) := fun j hj => ⟨⟨j - 1, by omega⟩, congrArg (Z.point F) (Nat.sub_add_cancel hj.1)⟩
  refine ⟨F, Set.range at_, fun δ w => ∑ i, δ (at_ i) * w i, fun p => p.1, {Z, Z.rev F},
    ⟨Invariant.empty F, ⟨by simp [used], by simp, ?_, nofun, nofun, fun _ => ?_⟩, ⟨?_, ?_⟩, nofun, by simp [used], ?_⟩,
    ⟨by rintro _ (rfl | rfl) <;> simp, ?_, fun _ => nofun⟩, by simp, by simp⟩
  · rintro δ _ - ⟨i, rfl⟩
    simp [F, round, Pi.single_apply]
  · rename_i δ _
    exact AddHomClass.isAddFreimanHom (AddMonoidHom.mk' (fun w : Str 6 => ∑ i, δ (at_ i) * w i)
      fun _ _ => by simp [mul_add, Finset.sum_add_distrib]) (Set.mapsTo_univ ..)
  · rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ hj hk h
    simp only [round] at hj hk
    simpa [F, round, before i j hj, before i k hk] using congrFun h i
  · rintro _ _ _ _ ⟨i, rfl⟩ ⟨l, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ - hj hk h
    simp only [round] at hj hk
    by_contra ne
    simpa [F, round, before i j hj, before i k hk, show i ≠ l from fun e => ne (e ▸ rfl)] using congrFun h i
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ - h
    simp only [round] at h
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases e : l = i
    · rw [e, before i j h, mul_zero]
    · rw [only_of_ne fun same => e (by rw [← round l, same, round]), zero_mul]
  · rintro _ (rfl | rfl)
    · exact lies
    · exact fun j hj => Z.point_rev F j (7 - j) ▸ lies _ (by omega)

open Birthday in
/-- Ten Feistel rounds on words of twelve bits, with one query, are a `Setting`. -/
theorem exists_setting : ∃ S : Setting (feistelNetwork Unit (Str 12)), S.q = 1 ∧ S.t = 3 :=
  ⟨⟨_, _, feistelNetwork_describes, 1, 3, by rw [card_str]; decide⟩, rfl, rfl⟩

open Birthday in
/-- The move that changes nothing is `Regular`. -/
theorem exists_regular {Tag X : Type} (net : Network r K Tag W X) (old : Finset (Chain r K X)) :
    Nonempty (net.Regular old old ∅) :=
  ⟨⟨id, fun _ _ => False, ∅, fun c hc => .inl ⟨c, hc, rfl, rfl, fun _ => .inl ⟨by simp, rfl⟩⟩, nofun, nofun⟩⟩

end SixRounds
