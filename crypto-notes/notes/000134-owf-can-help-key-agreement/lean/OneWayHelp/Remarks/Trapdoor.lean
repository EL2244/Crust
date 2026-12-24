import OneWayHelp.Protocol.Falsifiable
import OneWayHelp.Remarks.Guessing
import OneWayHelp.Remarks.Statements
import OneWayHelp.Remarks.Substrings
import OneWayHelp.World.Execution

/-!
# The helper from trapdoor functions

Remark 8.3. As in the insecure implementation, no block is safe and Bob requires none. Alice's public key describes a
trapdoor function `g`. Bob's secret key is `(b₁, b₂, b₃)`, his public key is `b₂`, and his reply is `(g b₁, b₃)`.
-/

noncomputable section
namespace OneWayHelp.Trapdoor
open Complexity Cryptography Filter Insecure

set_option synthInstance.maxSize 1024

section
variable {ℓ m : ℕ} (T : Trapdoor ℓ m) (κ : Param)

/-- What follows the trapdoor in Alice's key. It holds her row index and her passwords. -/
abbrev RestA : Type := Str (κ.val ^ 9)

/-- What follows `b₁` in Bob's key. -/
abbrev RestB (ℓ : ℕ) : Type := Str (κ.val ^ 5 - ℓ)

/-- The part `b₃`, which holds his column index. -/
def last (rest : RestB κ ℓ) : Str (κ.val ^ 5 - ℓ - κ.val) := substring κ.val _ rest

/-- **The construction.** -/
def toHelper : Helper κ where
  genA a := (substring 0 _ (T.gen (substring 0 m a)), line κ (substring m _ a : RestA κ))
  row _ _ := none
  list q j := (passwords κ (substring m _ q.1 : RestA κ) j, 0)
  dec q := some <| joined _ (T.invert (substring 0 m q.1, substring 0 m q.2.2))
    (joined _ q.2.1 (substring m (κ.val ^ 5 - ℓ - κ.val) q.2.2) : RestB κ ℓ)
  genB b := (substring 0 _ (substring ℓ _ b : RestB κ ℓ), line κ (last κ (substring ℓ _ b : RestB κ ℓ)))
  col _ _ := none
  req _ _ := none
  reply q := joined _ (T.eval (substring 0 m q.2.1, substring 0 ℓ q.1)) (last κ (substring ℓ _ q.1 : RestB κ ℓ))

/-- **The reduction** is given `g` and `g b₁`. It chooses the rest of both keys, and plays the challenger. -/
def simulate (B : Attack κ) (rest : RestA κ × RestB κ ℓ) (q : Str m × Str m) : Str ℓ :=
  let c : Session κ × Reply κ := ((substring 0 _ q.1, substring 0 _ rest.2), joined _ q.2 (last κ rest.2))
  let guess := B.passwords c
  substring 0 ℓ (B.key (c, fun j => if guess j = some (passwords κ rest.1 j) then some 0 else none))

variable {κ} (hℓ : ℓ ≤ κ.val) (hm : m ≤ κ.val)
include hℓ hm

/-- The keys have room for their parts. -/
theorem room : ℓ + m + κ.val + 4 * κ.val.log2 ≤ κ.val ^ 5 ∧ 4 * κ.val.log2 ≤ κ.val ^ 9 ∧ m ≤ κ.val ^ 10 := by
  have := Nat.log2_le_self κ.val
  have : 1024 * κ.val ≤ κ.val ^ 5 := κ.mul_le_pow 3
  have : 1024 * κ.val ≤ κ.val ^ 9 := κ.mul_le_pow 7
  have : 1024 * κ.val ≤ κ.val ^ 10 := κ.mul_le_pow 8
  omega

/-- The trapdoor, `b₁` and the rest of the two keys are uniform and independent. -/
theorem ex_keys (φ : Str m → RestA κ → Str ℓ → RestB κ ℓ → ℝ) :
    ((unif (KeyA κ × KeyB κ)).ex fun k =>
      φ (substring 0 m k.1) (substring m _ k.1) (substring 0 ℓ k.2) (substring ℓ _ k.2)) =
    (unif _).ex fun t => (unif _).ex fun restA => (unif _).ex fun b₁ => (unif _).ex (φ t restA b₁) := by
  have := room hℓ hm
  refine (ex_unif_pair _).trans (Eq.trans (Law.ex_congr _ fun a : KeyA κ => ?_)
    (ex_substrings (by omega) fun t restA => (unif _).ex fun b₁ => (unif _).ex (φ t restA b₁)))
  exact ex_substrings (by omega) (φ (substring 0 m a) (substring m _ a))

theorem uniformIndex :
    law (fun k : KeyA κ × KeyB κ => ((T.toHelper κ).session k.1 k.2, (T.toHelper κ).cell k.1 k.2)) =
      (law fun k : KeyA κ × KeyB κ => (T.toHelper κ).session k.1 k.2).prod (unif (Index κ)) := Law.ext' fun φ => by
  have := room hℓ hm
  let σ (t : Str m) (b₂ : PublicKey κ) : Session κ := (substring 0 _ (T.gen t), b₂)
  refine (ex_keys hℓ hm fun t restA _ rest => φ (σ t (substring 0 _ rest), line κ restA, line κ (last κ rest))).trans <|
    Eq.trans (Law.ex_congr _ fun t => ?_)
      (ex_keys hℓ hm fun t _ _ rest => (unif (Index κ)).ex fun j => φ (σ t (substring 0 _ rest), j)).symm
  have column (ψ : PublicKey κ → Line κ → ℝ) :
      ((unif (RestB κ ℓ)).ex fun rest => ψ (substring 0 _ rest) (line κ (last κ rest))) =
        (unif _).ex fun b₂ => (unif _).ex (ψ b₂) :=
    (ex_substrings (by omega) fun b₂ (b₃ : Str (κ.val ^ 5 - ℓ - κ.val)) => ψ b₂ (line κ b₃)).trans
      (Law.ex_congr _ fun b₂ => ex_unif_comp (law_line κ (by omega)) (ψ b₂))
  simp only [Law.ex_const]
  rw [column fun b₂ _ => (unif (Index κ)).ex fun j => φ (σ t b₂, j),
    Law.ex_congr _ fun restA => column fun b₂ c => φ (σ t b₂, line κ restA, c), Law.ex_comm]
  simp only [Law.ex_const, ex_unif_pair]
  exact Law.ex_congr _ fun b₂ => ex_unif_comp (law_line κ (by omega)) fun r => (unif _).ex fun c => φ (σ t b₂, r, c)

theorem hasTables (inverts : ∀ t v, T.invert (t, T.eval (T.gen t, v)) = v) :
    (T.toHelper κ).HasTables fun _ _ => none where
  row _ _ _ := rfl
  col _ _ _ := rfl
  safe _ _ _ _ := nofun
  required _ _ _ _ := nofun
  uniformIndex := T.uniformIndex hℓ hm
  uniformPasswords := Law.ext' fun φ => by
    have := room hℓ hm
    let ψ (b : KeyB κ) (t : Str m) (p : Index κ → Password κ) : ℝ :=
      φ ((substring 0 _ (T.gen t), (T.toHelper κ).pkB b), b, fun _ => 0, p)
    change ((unif (KeyA κ × KeyB κ)).ex fun k =>
        ψ k.2 (substring 0 m k.1) (passwords κ (substring m _ k.1 : RestA κ))) =
      (unif (KeyA κ × KeyB κ)).ex fun k => (unif _).ex (ψ k.2 (substring 0 m k.1))
    rw [ex_unif_pair, ex_unif_pair, Law.ex_comm, Law.ex_comm (unif (KeyA κ))]
    refine Law.ex_congr _ fun b => ?_
    refine (ex_substrings (by omega) fun t (restA : RestA κ) => ψ b t (passwords κ restA)).trans <|
      Eq.trans (Law.ex_congr _ fun t => ?_) (ex_substrings (by omega) fun t (_ : RestA κ) => (unif _).ex (ψ b t)).symm
    rw [Law.ex_const, ex_unif_comp (law_passwords κ le_rfl)]
  correct := by
    have := room hℓ hm
    refine (Law.pr_eq_zero _ fun k wrong => wrong (congrArg some ?_)).trans_le (by positivity)
    simp (disch := omega) only [Helper.message, Helper.pkA, Helper.pkB, toHelper, last, substring_substring,
      substring_joined_left, substring_joined_right, inverts, joined_substring]

/-- An adversary that wins the game finds `b₁`. -/
theorem wins_le (B : Attack κ) : (T.toHelper κ).wins B ≤ (law (simulate κ B)).ex T.inverted := by
  classical
  let finds (t : Str m) (restA : RestA κ) (b₁ : Str ℓ) (restB : RestB κ ℓ) : Prop :=
    simulate κ B (restA, restB) (T.gen t, T.eval (T.gen t, b₁)) = b₁
  calc (T.toHelper κ).wins B
    _ ≤ (unif (KeyA κ × KeyB κ)).pr fun k =>
        finds (substring 0 m k.1) (substring m _ k.1) (substring 0 ℓ k.2) (substring ℓ _ k.2) := by
      refine Law.pr_mono _ fun k wins => Eq.trans ?_ (congrArg (substring 0 ℓ) wins)
      simp only [Helper.challenge, Helper.message, Helper.pkA, toHelper, substring_substring hm]
      rfl
    _ = (unif _).ex fun t => (unif _).ex fun restA => (unif _).ex fun b₁ => (unif _).pr (finds t restA b₁) := by
      simp only [Law.pr_eq]
      exact ex_keys hℓ hm fun t restA b₁ restB => if finds t restA b₁ restB then 1 else 0
    _ = (law (simulate κ B)).ex T.inverted := by
      simp only [ex_law, inverted]
      rw [Law.ex_comm (unif (RestA κ × RestB κ ℓ))]
      simp only [ex_unif_pair]
      exact Law.ex_congr _ fun t => Law.ex_congr _ fun restA => Law.ex_comm ..

end

/-! ## Running time -/

section
variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ m : α → ℕ} {κ : α → Param}
  {T : ∀ a, Trapdoor (ℓ a) (m a)}

@[polytime] theorem oTime_gen {x : ∀ a, Str (m a)} (h : Offers e T O) (hx : PTime e x) :
    OTime e (fun a => (T a).gen (x a)) O := (oTree_snd <| h.call (fun a => Sum.inl (x a)) (ptree_tagged hx) :)

@[polytime] theorem oTime_eval {x : ∀ a, Str (m a) × Str (ℓ a)} (h : Offers e T O) (hx : PTime e x) :
    OTime e (fun a => (T a).eval (x a)) O :=
  (oTree_snd <| oTree_snd <| h.call (fun a => Sum.inr (.inl (x a))) (ptree_tagged (ptree_tagged hx)) :)

@[polytime] theorem oTime_invert {x : ∀ a, Str (m a) × Str (m a)} (h : Offers e T O) (hx : PTime e x) :
    OTime e (fun a => (T a).invert (x a)) O :=
  (oTree_snd <| oTree_snd <| h.call (fun a => Sum.inr (.inr (x a))) (ptree_tagged (ptree_tagged hx)) :)

variable (hℓ : PTime e ℓ) (hm : PTime e m) (hκ : PTime e κ)
include hℓ hm hκ

theorem offers_toHelper (hT : Offers e T O) : Offers e (fun a => (T a).toHelper (κ a)) O := by
  refine .helper ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only [toHelper, last] <;> oracletime

theorem offersRandom_simulate {B : ∀ a, Attack (κ a)} (hB : Offers e B O) :
    OffersRandom e (fun a => law (simulate (ℓ := ℓ a) (m := m a) (κ a) (B a))) O := by
  have coins : OPPT e (fun a => unif (RestA (κ a) × RestB (κ a) (ℓ a))) O := .unif (by ptime)
  have run : OTime (ext (ext e fun a => RestA (κ a) × RestB (κ a) (ℓ a)) fun p => Str (m p.1) × Str (m p.1))
      (fun p => simulate (κ p.1.1) (B p.1.1) p.1.2 p.2) fun p => O p.1.1 := by
    unfold simulate last
    oracletime
  exact coins.offersRandom (fun a => simulate (m := m a) (κ a) (B a)) run

end

/-! ## The reduction at all lengths -/

variable (c : ℕ)

/-- The helper uses the largest trapdoor functions whose descriptions fit into a public key. -/
def construction (T : (TDF c).Candidate) (κ : Param) : Helper κ := (T (c.nthRoot κ)).toHelper κ

theorem shortAnswers : ShortAnswers (∀ ℓ, Trapdoor ℓ (ℓ ^ c)) fun r => r :=
  shortAnswers_family ⟨0, Sum.inl 0⟩ .nat
    (by ptime : Recognized enc fun ℓ : ℕ => Str (ℓ ^ c) ⊕ Str (ℓ ^ c) × Str ℓ ⊕ Str (ℓ ^ c) × Str (ℓ ^ c))
    (by ptime : Bounded enc fun ℓ : ℕ => Str (ℓ ^ c) ⊕ Str (ℓ ^ c) ⊕ Str ℓ)

theorem blackBox_construction : BlackBox (construction c) :=
  have hκ : PTime (fun p : (TDF c).Candidate × Param => enc p.2) fun p => p.2 := PTree.self
  have hℓ := hκ.subtypeVal.nthRoot c
  (shortAnswers c).blackBox presentable_helpers
    (offers_toHelper hℓ (hℓ.powConst c) hκ (((shortAnswers c).offers _ Prod.fst).apply hℓ) :)

variable {c} (pos : 0 < c)
include pos

theorem fits (κ : Param) : c.nthRoot κ ≤ κ.val ∧ c.nthRoot κ ^ c ≤ κ.val :=
  have le := Nat.pow_nthRoot_le (a := κ.val) (.inl pos.ne')
  ⟨(Nat.le_self_pow pos.ne' _).trans le, le⟩

theorem reduces : Reduces helper (TDF c) (construction c) .univ :=
  reduces_of_lengthwise (fun Z n => (Z (.ceil n)).wins) (fun T ℓ => (T ℓ).inverted) (fun _ _ _ => id) (fun _ _ _ => id)
    (fun _ _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) (fun _ _ n B => law (simulate (.ceil n) B))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hℓ hn hB => offersRandom_simulate hℓ (hℓ.powConst c) (ptime_ceil hn) hB)
    (fun n => c.nthRoot (Param.ceil n)) (fun n => (Param.le_ceil n).trans_lt (Nat.lt_pow_nthRoot_add_one pos.ne' _)) <|
    .of_forall fun _ _ B => le_add_of_le_of_nonneg (wins_le _ (fits pos _).1 (fits pos _).2 B) (by positivity)

end Trapdoor

open Complexity Cryptography Trapdoor in
/-- **Remark 8.3.** -/
theorem trapdoorFunctionsGiveHelper : TrapdoorFunctionsGiveHelper := fun c pos =>
  have built : IsConstruction helper (TDF c) (construction c) :=
    ⟨blackBox_construction c, fun _ valid κ => ⟨_, hasTables _ (fits pos κ).1 (fits pos κ).2 (valid _)⟩⟩
  have presentable : Presentable (TDF c).Adversary := ⟨⟨0, (0 : Str 0)⟩, .nat, presentable_functions.answer⟩
  let ⟨S, efficient, works⟩ := (reduces pos).exists_machine (shortAnswers c) presentable shortAnswers_attacks id
    (fun _ _ => rfl) fun _ _ _ => id
  ⟨⟨_, built, S, efficient, fun d => works d trivial⟩,
    _, built, preservesSecurity_of_reduces (reduces pos).single (shortAnswers c) presentable⟩

end OneWayHelp
