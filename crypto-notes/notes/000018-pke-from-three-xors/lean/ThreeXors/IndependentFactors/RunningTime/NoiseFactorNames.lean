import ThreeXors.IndependentFactors.RunningTime.NoiseFactorSeedSpaces
import ThreeXors.IndependentFactors.RunningTime.NoiseFactorSites

/-! # Choosing a factor naming in polynomial time

If there are enough regions, a factor naming (Definition 25.9) can be chosen so that the names in the windows of posts
are computable in polynomial time (`UData.exists_names`). Together with computable factor tools, it gives generators of
the spaces of all aggregates of the noise factors (`UData.seedSpace`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Noise Lane Unif

noncomputable instance {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] {w : World Nd C X}
    {N : Sys w} (D : Data N) [D.IsCoded] {S : Keys.Sub X} (τ : Tools w.σ) [c : ∀ s, (τ.fall s).IsCoded]
    (ν : D.Names S τ.lam) : (D.coding τ ν).IsCoded := { fall := c }

namespace Time

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- Factor tools (Definition 25.9) have a constant number of stages, and their codes and descent data are computable in
polynomial time. -/
structure UTools (e : α → Unif.Tree) {σ : ∀ a, System (Nd a) (C a) (X a)} (τ : ∀ a, Tools (σ a))
    [∀ a s, ((τ a).fall s).IsCoded] : Prop where
  stages : ∃ b, ∀ a, (τ a).b = b
  rename : PTime e fun a => (τ a).rename
  scratch : PTime e fun a => (τ a).scratch
  fall : UFall (ext e fun _ => Srt) fun p => (τ p.1).fall p.2

variable {w : ∀ a, World (Nd a) (C a) (X a)} {N : ∀ a, Sys (w a)} {D : ∀ a, Data (N a)} [∀ a, (D a).IsCoded]
  {S : ∀ a, Keys.Sub (X a)}

/-- Those maps of a factor naming that enter the windows of posts are computable in polynomial time, and the steps of
the opening can be listed. -/
structure UNames (e : α → Unif.Tree) {lam : α → ℕ} (ν : ∀ a, (D a).Names (S a) (lam a)) : Prop where
  steps : Unif.Listed e fun a => Step (ν a).m
  bits : PTime e fun a => (ν a).bits
  home : PTime (ext e fun a => ((D a).geo (S a)).Cell × Word (ν a).m) fun p => (ν p.1).home p.2.1 p.2.2
  name : PTime e fun a => (ν a).name
  comp : UNaming e fun a => (ν a).comp

namespace UData

variable (h : UData e D) {τ : ∀ a, Tools (w a).σ}
include h

/-- There is a good and short factor naming that is computable. A search finds the length of the bit strings, and each
injective map matches two lists. The maps that enter no window of a post are taken from `Few.exists_names`. -/
theorem exists_names (S : ∀ a, Keys.Sub (X a)) {k m : α → ℕ} (hk : PTime e k)
    (words : Unif.Listed e fun a => Wd (C a)) (few : ∀ a, (D a).Few (k a)) (hm : ∀ a s, ((τ a).fall s).m ≤ m a)
    (hK : ∀ a, areas (k a) (τ a).b (m a) ≤ Fintype.card (C a).Area) :
    ∃ ν : ∀ a, (D a).Names (S a) (τ a).lam, UNames e ν ∧ ∀ a, (ν a).Good ∧ (ν a).Short (k a) := by
  have geo := h.geo S
  have chunks := h.sys.world.sys.codes.chunk
  -- With H chunks, there are at least H^(272k) names. So the powers of H up to this one are computable.
  have pos (a) : 0 < Fintype.card (C a).Chunk := Nat.zero_lt_two.trans_le (few a).two_le
  have room (a) {j : ℕ} (hj : j ≤ 272 * k a) : Fintype.card (C a).Chunk ^ j ≤ Nat.card (Wd (C a)) := by
    have := (le_areas ..).trans (hK a)
    simpa [Nat.card_fun] using Nat.pow_le_pow_right (pos a) (show j ≤ Fintype.card (C a).Area by omega)
  have bd (j : ℕ) (hj : j ≤ 272 := by omega) : PBound e fun a => Fintype.card (C a).Chunk ^ (j * k a) :=
    words.pbound_card.of_le fun a => room a (Nat.mul_le_mul_right _ hj)
  have pow (j : ℕ) (hj : j ≤ 272 := by omega) : PTime e fun a => Fintype.card (C a).Chunk ^ (j * k a) :=
    .powNat (.fintypeCard chunks) (by ptime) (bd j hj)
  -- Search for a length `n` that gives every unknown term its own bit string, but leaves the strings few.
  obtain ⟨n, hn, len⟩ := PDec.exists_ptime_nat (p := fun a n => Fintype.card (C a).Chunk ^ (90 * k a) ≤ 2 ^ n ∧
      ¬Fintype.card (C a).Chunk ^ (182 * k a) < 3 ^ n) (bd 182)
    ((PDec.le_pow (pow 90).weaken (.const 2) .var).and (PDec.lt_pow (pow 182).weaken (.const 3) .var).not) fun a => by
      obtain ⟨n, le, le'⟩ := exists_word_length (few a).two_le (90 * k a)
      have := (few a).pos
      replace le' := le'.trans (Nat.pow_le_pow_right (pos a) (show _ ≤ 182 * k a by omega))
      exact ⟨n, (Nat.lt_pow_self (by decide)).le.trans le', le, le'.not_gt⟩
  have short (a) := not_lt.1 (len a).2.2
  have finite (a) : Finite (Word (n a)) := .of_injective _ (Naming.entries Bool _).injective
  have strings := listed_word hn ((bd 182).of_le short)
  -- Match lists to get the four maps that must be computable.
  obtain ⟨bits, hbits⟩ := geo.debts.exists_embedding strings fun a =>
    let ⟨_, inj⟩ := exists_injective_word (((few a).debts (S a)).card_le.trans (len a).2.1)
    Nat.card_le_card_of_injective _ inj
  obtain ⟨home, hhome⟩ := (geo.cells.prod strings).exists_embedding words fun a => (((few a).cells (S a)).prod
    ⟨(few a).two_le, finite a, (card_word_le _).trans (short a)⟩).le.trans (room a (by omega))
  obtain ⟨name, hname⟩ := geo.names.exists_embedding words fun a => ((few a).names (S a)).le.trans (room a (by omega))
  have full : UPadTree e fun a => (w a).σ.padTree (D a).J (w a).σ.last (τ a).lam :=
    uPadTree_padTree h.sys.world.sys h.indices h.sys.world.sys.last
  obtain ⟨comp, hcomp⟩ := UNaming.exists_of_card_le ((geo.conts.prod geo.bits).prod (full.nodes.prod full.nodes))
    chunks (l := fun a => 4 * k a) (by ptime) (bd 4) fun a =>
      have nodes := (few a).nodes.padNodes (σ := (w a).σ) (w a).σ.last (τ a).lam
      ((((few a).conts.prod (few a).inputs).prod (nodes.prod nodes)).mono (b := 4 * k a)).card_le
  -- Take the remaining maps from any good naming.
  choose ν good hν using fun a => (few a).exists_names (S a) (hm a) (hK a)
  exact ⟨fun a => ⟨n a, 4 * k a, bits a, Function.curry (home a), (ν a).node, name a, (ν a).debt, (ν a).blank, comp a⟩,
    ⟨listed_step hn ((bd 182).of_le short), hbits, hhome.unlam, hname, hcomp⟩, fun a =>
    ⟨⟨(bits a).injective, (home a).injective, (good a).node, (name a).injective, (good a).debt,
      fun s => (congrArg _ (hν a).l).ge.trans ((good a).short s)⟩, rfl, short a⟩⟩

variable [∀ a s, ((τ a).fall s).IsCoded] (hτ : UTools e τ) {ν : ∀ a, (D a).Names (S a) (τ a).lam} (hν : UNames e ν)
include hτ hν

/-- Computable factor data, tools and names give computable gadgets. -/
theorem coding : UCoding e fun a => (D a).coding (τ a) (ν a) := by
  have geo := h.geo S
  have := h.sys.me
  have sort : PTime e fun a => Data.sort (N := N a) :=
    .lam geo.lanes (Lane.ptime_sort h.sys.me.weaken (PTime.var.fst.subtypeVal.pair PTime.var.snd))
  have kind : PTime (ext e fun a => ((D a).geo (S a)).Debt) fun p => (D p.1).kind (S p.1) p.2 := by
    refine .sumCases (f := fun p : Σ a, _ => (D p.1).kind (S p.1)) .var ?_ ?_
    · refine Geo.VDebt.ptimeCases (f := fun (p : Σ p : Σ a, _, _ × ((D p.1).geo (S p.1)).Ed) y =>
        (D _).kind _ (.inl (y, p.2.2))) PTime.var.fst ?_ ?_ ?_ ?_ <;> unfold Data.kind <;> ptime
    · refine Geo.IDebt.ptimeCases (f := fun (p : Σ p : Σ a, _, ((D p.1).geo (S p.1)).IDebt) y =>
        (D _).kind _ (.inr y)) .var ?_ ?_ ?_ <;> unfold Data.kind <;> ptime
  have up := geo.pull _ (ptree_ext (ι := fun a => ((D a).geo (S a)).Debt))
  exact ⟨geo, h.sys.world.sys, h.indices, .const _, hν.steps, hτ.stages, sort,
    .lam geo.debts ((sort.weaken.app _ _ (up.lane (up.target .var))).pair kind), hτ.rename, hτ.scratch, hτ.fall,
    hν.bits, hν.home, hν.name, hν.comp⟩

/-- The aggregates of the noise factors can be listed, and generators of their spaces computed, in polynomial time. -/
theorem seedSpace (points : PBound e fun a => 2 ^ Fintype.card (X a)) :
    USpaces e fun a => ((D a).coding (τ a) (ν a)).setting.seedSpace := (h.coding hτ hν).seedSpace points

end UData

end Time

end Pke.IndependentFactors
