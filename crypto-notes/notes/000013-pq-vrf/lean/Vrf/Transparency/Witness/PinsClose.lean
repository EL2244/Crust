import Vrf.Transparency.Main.Cascade
import Vrf.Transparency.Main.Changes
import Vrf.Transparency.Main.Histories
import Vrf.Transparency.Main.Trees
import Vrf.Transparency.Main.Planted
import Vrf.Transparency.Main.Tight
import Vrf.Transparency.Main.Hiding
/-! # Pins: where the finders look, what a cascade verifies, and two bounds beside oracles -/
set_option exponentiation.threshold 600
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Fintype Vrf.Nizk Vrf.Core Merkle
/-- The finder of the audited run reads its list alone, and the list names only the public keys of audited epochs. -/
theorem run_finder {G₀ G U Y Key Pub Pk D N Z P K : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
    (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (B : World R V _)
    (o : Agreement.Run U Y Pub Pk D N P) (ks : List Key) :
    Agreement.Run.finder L pub T Γ B = finder Γ B (·.proofs) (fun o w => o.suspects T (keys w)) (Agreement.Holds L pub T) ∧
    ∀ p k k', .inl (p, k, k') ∈ o.suspects T ks → ∃ i ≤ o.e', o.pk i = p :=
  ⟨rfl, fun p k k' => by simp +contextual [Agreement.Run.suspects, Agreement.pairs]⟩
open Anchored in
/-- The anchored list names only audited public keys and the places of entries that the clients rebuilt. With marks the list is
the same, on the entries that the clients rebuild there. -/
theorem anchored_places {X Key S F Sh Ch C Sd A P : Type} [Field F] [AddCommGroup Sh] {n} (c : Cipher Key F Sh) (H : Hash X S F C Sd) (ρ) (ks)
    (g : Fin (n + 1) → Anchored.Gen S F Sh C A) (seen) (o : Changed.Fork X Key S F Sh Ch C A P n) :
    (∀ s k k', .key s k k' ∈ Anchored.suspects c H ks g seen → ∃ j, ((g j).pk.odd, (g j).pk.seed) = s) ∧
    (∀ p y r r', .seal p y r r' ∈ Anchored.suspects c H ks g seen → ∃ a ∈ seen, a.1.1 = p ∧ a.1.2.1 = y ∧ a.2 = r) ∧
    o.suspects c H ρ ks = Anchored.suspects c H ks o.g
      (Changed.rebuilt c H ρ o.x (o.g o.j).pk o.a ++ Changed.rebuilt c H ρ o.x (o.g o.j').pk o.a') := by
  refine ⟨?_, ?_, rfl⟩ <;>
    simp only [Anchored.suspects, List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false, exists_false, or_false, false_or]
  · rintro s k k' ⟨j, -, ⟨a, b⟩, -, e⟩; cases e; exact ⟨j, rfl⟩
  · rintro p y r r' ⟨a, m, z, -, e⟩; cases e; exact ⟨a, m, rfl, rfl, rfl⟩
open Anchored in
/-- A client rebuilds one entry for each opening that it was sent, under the key in it, with marks and without. -/
theorem rebuilt_keys {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd)
    (ρ : Changed.Rule F C A) (x p y d chain past) :
    let sent := past.reverse.map (·.2.2.2.r) ++ chain.map (·.r)
    (Answer.rebuilt c H x p (.present y d chain past)).map (·.2) = sent ∧ Answer.rebuilt c H x p (.absent y) = [] ∧
    (Changed.rebuilt c H ρ x p (.present y d chain past)).map (·.2) = sent ∧ Changed.rebuilt c H ρ x p (.absent y) = [] := by
  have a : ∀ y d, (follow c H x p y d chain).1.map (·.2) = chain.map (·.r) := by
    induction chain with | nil => intros; rfl | cons o l ih => intros; simp [follow, ih]
  have b : ∀ y d, (Changed.follow c H ρ x p y d chain).1.map (·.2) = chain.map (·.r) := by
    clear a; induction chain with | nil => intros; rfl | cons o l ih => intros; simp [Changed.follow, ih]
  simp [Answer.rebuilt, Changed.rebuilt, a, b, Function.comp_def]
/-- A cascade verifies the proofs of the two lookups, each at the label before it, and of the rows up to the later epoch, and no
others. The reduction prints two of these for one key and input, or its default. -/
theorem cascade_claims {Q D N : Type} {R : Q → Type} (S : Verifier Q R) (H : Cascade.Point S → S.In) (o : Cascade.Run S D N) (c₀) :
    (∀ c, c ∈ o.claims H ↔ c ∈ (Cascade.walk H o.x o.a.1).1 ∨ c ∈ (Cascade.walk H o.x o.a'.1).1 ∨
      ∃ i < o.e', ∃ r ∈ o.rows i, c.1.1 = r.1 ∧ (c.1.2.1, c.1.2.2, c.2) ∈ r.2) ∧
    (∀ u, Cascade.walk H u [] = ([], u)) ∧
    (∀ u k v π l, Cascade.walk H u ((k, v, π) :: l) =
      (((k, u, v), π) :: (Cascade.walk H (H (k, u, v)) l).1, (Cascade.walk H (H (k, u, v)) l).2)) ∧
    ∃ f : Cascade.Run S D N → S.Claim × S.Proof, (∀ B, Cascade.twoProofs H B c₀ () = f <$> B) ∧ (f o = c₀ ∨ ∃ v v',
      (((f o).1.1, (f o).1.2.1, v), (f o).1.2.2) ∈ o.claims H ∧ (((f o).1.1, (f o).1.2.1, v'), (f o).2) ∈ o.claims H) := by
  refine ⟨fun ⟨⟨k, u, v⟩, π⟩ => ?_, fun _ => rfl, fun _ _ _ _ _ => rfl, _, fun _ => rfl, ?_⟩
  · simp only [Cascade.Run.claims, List.mem_append, List.mem_flatMap, List.mem_range, Option.mem_toList, List.mem_map, or_assoc,
      Option.mem_def]
    refine or_congr_right (or_congr_right (exists_congr fun i => and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ => ?_))
    exact ⟨fun ⟨a, m, e⟩ => by cases e; exact ⟨rfl, m⟩, fun ⟨e, m⟩ => ⟨_, m, by cases e; rfl⟩⟩
  · beta_reduce
    cases h : List.find? _ (o.claims H ×ˢ o.claims H) with
    | none => exact .inl rfl
    | some c =>
      have e := List.find?_some h
      simp only [decide_eq_true_eq] at e
      have m := List.pair_mem_product.1 (List.mem_of_find?_eq_some h)
      obtain ⟨⟨⟨k, u, v⟩, π⟩, ⟨k', u', v'⟩, π'⟩ := c
      obtain ⟨rfl, rfl⟩ : k = k' ∧ u = u' := ⟨e.1, e.2.1⟩
      exact .inr ⟨v, v', m.1, m.2⟩
/-- For pointers the reduction prints the server's two proofs, and the list names the two records of one version. -/
theorem pointers_proofs {Q Pk Salt C D N : Type} {R : Q → Type} (S : Verifier Q R) (key : Pk → S.PK) (T : Tree Pk S.Out D N)
    (o : Pointers.Fork Pk S.In Salt C S.Out D N) (B : Prog Q R (Pointers.Fork Pk S.In Salt C S.Out D N × S.Proof × S.Proof)) :
    Pointers.twoProofs S key B () = (fun (o, π, π') => ((key o.pk, o.x, π), π')) <$> B ∧
    ∀ a b, .inl (a, b) ∈ o.suspects T → a.1 = o.pk ∧ b.1 = o.pk ∧ a.2.2.1 = o.x ∧ b.2.2.1 = o.x ∧ a.2.2.2.1 = b.2.2.2.1 ∧
      o.a.chain[a.2.2.2.1]? = some (a.2.1, a.2.2.2.2) ∧ o.a'.chain[b.2.2.2.1]? = some (b.2.1, b.2.2.2.2) := by
  refine ⟨rfl, fun a b h => ?_⟩
  simp only [Pointers.Fork.suspects, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at h
  obtain ⟨r, m, e⟩ := h
  cases e
  exact ⟨rfl, rfl, rfl, rfl, rfl, List.getElem?_zip_eq_some.1 (List.mk_mem_zipIdx_iff_getElem?.1 m)⟩
/-- The finder for extraction prints the published key with two extracted keys. -/
theorem extract_finder {G₀ G X U Y Key Pub Pk D N Z P K σ : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
    (s : Extract.Setup R₀ X U Y Key Pub Pk N) (B : World (Extract.Hashes R X U Pk Y D N) V (Extract.Published Pk N P × σ)) (B')
    (Γ : System s.L.rel V P K) : ∃ f : Pk × List Key → Option (Pk × Key × Key),
    Extract.finder s B B' Γ = (fun r => f r.1.2) <$> Γ.ideal true (Extract.game s B B') ∧
      ∀ a, ∀ b ∈ f a, b.1 = a.1 ∧ b.2.1 ∈ a.2 ∧ b.2.2 ∈ a.2 :=
  ⟨fun a => ((a.2 ×ˢ a.2).find? fun k => k.1 ≠ k.2 ∧ s.L.opens (s.pub a.1) k.1 ∧ s.L.opens (s.pub a.1) k.2).map (a.1, ·), rfl, fun a b h => by
    obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, List.pair_mem_product.1 (List.mem_of_find?_eq_some e)⟩⟩
/-- The bound for one generation of the anchored directory holds beside a random oracle. -/
theorem anchored_oracles {X K S F C Sd Pf : Type} [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S]
    [Fintype Sd] [Nonempty Sd] (inn out : K →+ F) (ν : ℕ → PMF Bool) (j q m : ℕ)
    (D : Prog _ (Two (fun _ : Bool × F => F) (Tell.Reply (Anchored.All.Ans X S F C Pf Sd fun _ : ℕ => Bool) F (Alternating.Pub S F))) Prop)
    (a : Law.Calls Sum.isLeft D q) (b : Law.Calls (fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false) D m)
    (s : Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out) (hq : q ≤ 2 ^ 128) (hm : m < 2 ^ 126) :
    |Ideal.ideally fun P => (Anchored.labelling (Ideal.keyed inn out P)).fresh (Anchored.world ν) j (Ideal.fixing P D)| ≤
      2.01 * q / 2 ^ 128 + (m + 1) ^ 2 / 2 ^ 318 := by
  have := (((tight_generation X K S F C Sd _ Pf _ inn out ν j q m).2 D a
    (by convert b using 2 with x; rcases x with _ | ((_ | _) | _) | _ | _ <;> rfl)).2 s hq).2.1 hm (Nat.zero_le _)
  exact_mod_cast this
open Vrf.Vole Nets in
/-- Theorem 2 with planted labels, for the AES directory at ref.py's parameters. Every block but the two reserved ones is an
input, and under a key that opens the public key every label but its two blocks is the label of one. -/
theorem planted_aes (S : Type) [Fintype S] [Nonempty S] (r₀ r₁ : Nets.Block) (ne : r₀ ≠ r₁) (H : Env S fun _ => Nets.Block) (N : ℕ) [NeZero N]
    (c ν D q n : ℕ) (o e) (cut : List (Nets.Block × Nets.Block) → List (List (Nets.Block × Nets.Block))) :
    let P := Block.Padding.all ne
    let J := (aesRotate (padded 14 10 109 c 2).G.K S P).jobs (ν := ν) o D
    let L := Block.labelling (S := S) aesPerm P
    let Γ := directory (padded 14 10 109 c 2) e J
    let W := Block.world H P (directoryLaw _ e J)
    (P.r₀ = r₀ ∧ P.r₁ = r₁ ∧ ∀ u, u ≠ r₀ → u ≠ r₁ → ∃ x, P.pad x = u) ∧
    (∀ a k y, L.opens a k → y ≠ a.c₀ → y ≠ a.c₁ → ∃ x, L.label k a (P.pad x) = y) ∧
    ∀ A : Attacker _ _ Nets.Block Nets.Block _ _ _ _ N, (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (run cut b A).Fits q n) →
    |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
      2 * (N + 1) * ((D + 2) * zkErr (padded 14 10 109 c 2) (41 * ν + 648) (q + n * (2 * c + 82 * ν + 92048)) n) + 4 * N / (2 ^ 128 - 1) +
      ∑ b, ∑ two, ∑ test, ∑ j : Fin N, |prp W (fun k x => pure (aesPerm k x))
        (Block.reduction P (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> run cut b A)))| := by
  intro P J L Γ W
  have r := aesRounds (padded 14 10 109 c 2).G.K S P ν D o
  obtain ⟨once, sec, law, -⟩ := serves _ _ _ _ _ _ _ _ e _ J _ (paddedSized c 2).2.1 r
  refine ⟨⟨rfl, rfl, fun u a b => ⟨⟨u, a, b⟩, rfl⟩⟩, (planting_block Unit _ S Nets.Block Unit Unit (fun _ => Unit) N aesPerm r₀ r₁ ne).1,
    fun A hc hf => ?_⟩
  have := (planting_block _ _ S Nets.Block _ _ _ N aesPerm r₀ r₁ ne).2 Γ id cut H _ _ _ _ _ _ q n A once law
    (conceals _ _ _ _ _ _ _ _ e _ J _ (paddedSized c 2).2.1 r (show 128 ≤ card Aes.Str by simp) two_pos) (fun w => congrFun sec w) hc hf
  have b : (card Nets.Block : ℝ) = 2 ^ 128 := by rw [card_fun, ZMod.card, card_prod, card_fin, card_fin]; norm_num
  have d : (card (BitVec 128) : ℝ) / (card Nets.Block * (card Nets.Block - 1)) = 1 / (2 ^ 128 - 1) := by
    rw [← card_congr spelled.symm, b, ← div_div, div_self (by positivity)]
  rw [(paddedSized c 2).2.2, show (padded 14 10 109 c 2).z.counters = c from rfl,
    show max (90752 + 2 * (41 * ν + 648) + 2 * c) (90752 + 2 * (41 * ν + 648)) = 2 * c + 82 * ν + 92048 by omega,
    d, card_option, card_fin, mul_one_div] at this
  push_cast at this
  rwa [add_assoc (D : ℝ), one_add_one_eq_two] at this
end Vrf.Transparency.Witness
