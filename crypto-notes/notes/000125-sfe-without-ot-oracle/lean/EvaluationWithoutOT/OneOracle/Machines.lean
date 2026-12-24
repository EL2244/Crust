import EvaluationWithoutOT.OneOracle.Machines.StoredAdvice

/-!
# From counting queries to polynomial time

The paper makes computation free by giving everybody a PSPACE oracle. Our oracle does the computing itself. It has three
parts.

* A listing of the honest protocols (`Listing`).
* A table of advice, for uniform attacks on uniform protocols (`StoredAdvice`).
* A listing of the attacks on all protocols, including those that use this listing (`SelfReference`).

A query to a listing can be answered with a few queries to the random oracle, and the table has few bits. So the whole
gives an adversary no more than the random oracle and some advice would (`Security`).
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity RandomOracle

variable {Ω Q R Z α β ι J : Type} [Coded Z] [Coded α] [Coded β]

/-- Protocols have the oracle `O₁` and adversaries have `O`. The honest protocols, run on `o`, are efficient, and the
games have security `T`. -/
structure Realizes (o : Q → R) (O₁ O : Oracle) (honest : ι → ℕ → QueryProtocol Q R Z) (T : ℕ → ℕ)
    (games : J → Game Q R α β) : Prop where
  efficient : ∀ i, Protocol.IsEfficient .uniform O₁ fun κ => (honest i κ).run o
  secure : ∀ j, (games j).Secure o O T

/-- The oracle with the listings `H` and `F`, whose table begins with `τ`. -/
private def assemble (H F : (Q → R) → Oracle) (τ : BitString) (o : Q → R) : Oracle :=
  join (H o) (join (tally (τ.getD · false)) (F o))

/-- Up to the length `n`, the final oracle depends on only `n` bits of the table, and only on shorter calls to `F`. -/
private theorem assemble_agrees (H F : (Q → R) → Oracle) (table : ℕ → Bool) (o : Q → R) (n : ℕ) :
    AgreeUpTo n (assemble H (below (firstBits table n).length F) (firstBits table n) o)
      (join (H o) (join (tally table) (F o))) := fun z (short : z.length ≤ n) =>
  match z with
  | [] | false :: _ | [true] => rfl
  | true :: b :: z => by
    have : z.length < n := Nat.lt_of_succ_lt short
    cases b <;> simp [assemble, join, tally, below, firstBits, this]

/-- If the games are rarely won and the attacks rarely fail, then there is one oracle for all of them. The protocols
under attack get either the `whole` of it, or only the listing of the honest protocols. In the second case it is enough
that the attacks work against protocols whose queries are in `ok`. -/
theorem RandomOracle.exists_realizes [Readable Z] [Nonempty β] [Countable ι] [Countable J] (W : RandomOracle Ω Q R)
    {ok : Set Q} (whole : Bool) (all : whole = true → ok = Set.univ) {honest : ι → ℕ → QueryProtocol Q R Z} {T : ℕ → ℕ}
    {games : J → Game Q R α β} {goals : List Goal} (runs : ∀ i, W.Runs ok (honest i))
    (short : ∀ j, (games j).ShortInputs) (rare : ∀ j, W.RarelyWon T (games j)) (covered : ∀ G ∈ goals, G.Covered W ok) :
    ∃ ω O₁ O₂, W.Typical ω ∧ Realizes (W.answer ω) (bif whole then join O₁ O₂ else O₁) (join O₁ O₂) honest T games ∧
      ∀ G ∈ goals, G.Reached (bif whole then join O₁ O₂ else O₁) (join O₁ O₂) := by
  let _ : Coded ι := .comap _ (Countable.exists_injective_nat ι).choose_spec
  let _ : Coded J := .comap _ (Countable.exists_injective_nat J).choose_spec
  -- The two listings are chosen first, as functions of the random oracle.
  obtain ⟨H, hH, efficient⟩ := exists_honest_listing runs
  have thrifty (F τ) (hF : W.Thrifty Set.univ F) : W.Thrifty Set.univ (assemble H F τ) :=
    hH.univ.join ((thrifty_const _).join hF)
  obtain ⟨F, hF, attacks⟩ := exists_attack_listing (G := goals.get) (fun g => covered _ (List.get_mem ..))
    (fun F τ => bif whole then assemble H F τ else H) fun F τ hF => by
      cases whole
      exacts [hH, all rfl ▸ thrifty F τ hF]
  -- Then the random oracle is fixed, so that the attacks work and the games are secure whatever the table is.
  obtain ⟨ω, typical, listed, secure⟩ := attacks.exists_both <|
    mostly_secure (B := fun τ => assemble H (below τ.length F) τ) (fun τ => thrifty _ τ (hF.below _)) short rare
  -- Last, the table is filled with the advice that the attacks need.
  obtain ⟨table, reached⟩ := exists_tally listed
  have agree := assemble_agrees H F table (W.answer ω)
  refine ⟨ω, H (W.answer ω), join (tally table) (F (W.answer ω)), typical,
    ⟨?_, secure _ fun n => ⟨_, length_firstBits table n, agree n⟩⟩, fun G hG => ?_⟩
  · cases whole
    exacts [efficient _ [] _ fun _ => rfl, efficient _ [false] _ fun _ => rfl]
  · obtain ⟨g, rfl⟩ := List.get_of_mem hG
    cases whole
    exacts [reached _ _ (fun _ _ _ => rfl) g, reached _ _ agree g]

end EvaluationWithoutOT
