import Vrf.Vole.QuantumHide.Figures
import Vrf.Vole.QuantumHide.EndingsWitness
import Vrf.Vole.QuantumHide.CipherDigests
import Vrf.Vole.QuantumHide.CipherLifts
import Vrf.Qrom.Proof.Samples.WitnessTop
import Vrf.Math.SteadyLaws
/-! # The premises of the quantum claims side by side, with a player that queries in superposition -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Gadget Shape Fintype Nizk Qrom Witness Quantum
open Vrf.Qrom.Samples.Witness (two mass_two)

section Player
variable {G Z St P : Type} {RG : G → Type} {V : Z → Type} [∀ z, Nonempty (V z)]
/-- Hashes two points in superposition, asks for a proof, and hashes once more. -/
def foe (z z' : Z) (s : St) : Attacker Unit (Ask G Z St Unit) (Ask.Reply RG V P) Prop :=
  ⟨two, fun b => if b.2.1 0 = 0 then ((√2 : ℝ) : ℂ)⁻¹ else 0, fun _ =>
    .layer Finset.univ (fun x => .ask (.hash (if x = 0 then z else z')) fun v => .ret (if v = Classical.arbitrary (V _) then 1 else 0))
      (.ask (.prove s ()) fun π => .ask (.hash z) fun v => .ret (π.isSome ∧ v = Classical.arbitrary (V _)))⟩
theorem foe_caps (z z' : Z) (s : St) {o : Ask G Z St Unit → Bool} {ok : Prog _ (Ask.Reply RG V P) (ZMod 2) → Prop}
    (h : ∀ y (f : V y → ZMod 2), ok (.ask (.hash y) fun v => .ret (f v))) (n : o (.prove s ()) = false) :
    ((foe z z' s).tree ()).Caps o ok 1 1 1 :=
  ⟨fun _ => h .., (Finset.card_fin 1).le, le_rfl, Bool.toNat_le _, fun _ => ⟨by rw [n]; exact Bool.toNat_le _, fun _ => trivial⟩⟩
/-- On any hashes this attacker has one slot in one layer, one classical hash call and one request. -/
theorem foe_plays (z z' : Z) (s : St) : let A : Attacker Unit _ (Ask.Reply RG V P) Prop := foe z z' s
    A.Meets (· matches .hash _) (Law.Plain (fun c => !(c matches .prove ..)) · 1) 1 1 1 ∧
    Law.Calls (· matches .prove ..) (A.tree ()).skel 1 ∧ Plays 1 1 1 1 1 (A.shadow ()) := by
  intro A
  have asks {o : Ask G Z St Unit → Bool} (h : ∀ y, o (.hash y) = false) : Law.Calls o (A.tree ()).skel 1 :=
    ⟨Bool.toNat_le _, fun _ => ⟨by rw [h]; exact Nat.zero_le _, fun _ => trivial⟩⟩
  refine ⟨⟨mass_two, fun _ => foe_caps z z' s (fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩) rfl⟩, asks fun _ => rfl, plays_of
    ⟨A, ⟨mass_two, fun _ => foe_caps z z' s (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩) rfl⟩, .refl _⟩ ?_⟩
  exact calls_shadow_skel (foe_caps z z' s (o := hashC) (ok := (Law.Calls proveC · 0)) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) rfl)
    (fun _ => id) (asks fun _ => rfl) _
end Player
/-- A random oracle from 256 bits to 256 bits is a steady side world. -/
theorem side_steady : Math.Steady (Env.random fun _ : Long => unif Long) := Math.steady_random _

abbrev leanRun := keyed All (.direct named)
abbrev leanHash := keyed Long .hashed
abbrev treeRun := heaped _ (CipherWitness.All Unit) (.direct (.refl _))
abbrev treeHash := heaped Long Long .hashed
/-- The statement 1 is served on the heap. -/
theorem tree_valid {Q : Type} {RG : Q → Type} : Wits.Valid (S := CipherWitness.start.S) (R := CipherWitness.start.R) (RG := RG)
    fun s => pure (if s = (1 : Math.Gf 128) then some (1, Real.say _) else none) := fun s => ⟨trivial, fun y e => by
  obtain ⟨a, b⟩ := Option.ite_none_right_eq_some.1 e
  clear e; subst a; cases b
  exact ⟨Real.holds_one _, fun _ e => one_ne_zero (congrFun e (0 : Fin 840))⟩⟩
/-- The premises for correlated trees hold at nine trees and 112 bits, on a running transcript, with digests, and at the sizes of LeanSizes. -/
theorem lean_met : (leanRun.Fine ∧ leanRun.sa = .direct named ∧ leanRun.z.covers ∧ 2 ^ card leanRun.Head ≤ card leanRun.Com ∧
      Nonempty (Script (S := leanRun.S) leanRun.R leanRun.z.Salt ↪ leanRun.z.D)) ∧
    (leanHash.Fine ∧ leanHash.z.covers ∧ 2 ^ card leanHash.Head ≤ card leanHash.Com) ∧
    card leanHash.Head = 128 ∧ 9 ≤ leanHash.G.τ ∧ ∑ i, (leanHash.G.n i + 1) ≤ 128 ∧ card leanHash.z.Salt = 2 ^ 256 :=
  ⟨⟨fine .., rfl, rfl, by simp [ZMod.card], ⟨.refl _⟩⟩, ⟨fine .., rfl, by simp [ZMod.card]⟩, card_fin _, le_rfl, by decide, by simp [ZMod.card]⟩
/-- The premises for one tree hold on the heap of 22,528 leaves, in the same three cases. -/
theorem whole_met : (treeRun.Fine ∧ treeRun.sa = .direct (.refl _) ∧ Nonempty (Script (S := treeRun.S) treeRun.R treeRun.z.Salt ↪ treeRun.z.D)) ∧ treeHash.Fine ∧
    card treeHash.Seed = 2 ^ 128 ∧ card treeHash.z.Salt = 2 ^ 256 ∧ card treeHash.Com = 2 ^ 256 ∧
    (treeHash.tree.1.leaves ++ treeHash.tree.2.leaves).length ≤ 2 ^ 15 :=
  ⟨⟨tree_fine .., rfl, ⟨.refl _⟩⟩, tree_fine .., Real.card_bits _, Real.card_bits _, Real.card_bits _,
    (List.Nodup.length_le_card CipherWitness.tree_formed.1).trans (CipherWitness.card_leaf.trans_le (by norm_num))⟩
/-- The premises on endings hold for no third hash and one last hash at degree 2, and for one hash of 137 bits on one tree. -/
theorem endings_met : (qref.Fine ∧ qrefEnd.Ok (S := qref.S) qref.R ∧ card qref.G.Chal = 2 ^ 112 ∧ qref.z.counters = 2 ^ 32 ∧
      qref.z.num = 2 ^ (112 - 64) / 2 * 2 ^ 112 ∧ qref.z.den = 2 ^ (64 + 112) ∧ qref.sa = .direct (.refl _) ∧
      Nonempty (Script (S := qref.S) qref.R qref.z.Salt ↪ qref.z.D)) ∧
    (chain2.Fine ∧ (Ending.two).Ok (S := chain2.S) (X := chain2.X) chain2.R ∧ chain2.z.covers ∧ 2 ^ card chain2.Head ≤ card chain2.Com) ∧
    oneHash.Fine ∧ (Ending.one _ sevenths).Ok (S := oneHash.S) (X := oneHash.X) oneHash.R ∧ oneHash.sa = .direct (.refl _) ∧
      Nonempty (Script (S := oneHash.S) oneHash.R oneHash.z.Salt ↪ oneHash.z.D) :=
  ⟨⟨gates_fine _ _ _ trivial, ⟨⟨nofun⟩, rfl⟩, chal_bits, rfl, rfl, rfl, rfl, ⟨.refl _⟩⟩, ⟨gates_fine _ _ _ trivial, ⟨⟨nofun⟩, rfl⟩, rfl, by simp [ZMod.card]⟩,
    ⟨Crt.exact_11_121, Real.graded _, @Normal.Trees.Witness.finite_pt _ _ _ (inferInstanceAs (Finite (Crt.even 11 121).K))
      (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Leaf)) (inferInstanceAs (Finite (Option _))), trivial, rfl⟩,
    show 2 * max 2 (8 + 1) < card (Math.Gf 128) by rw [Real.card_gf]; norm_num, rfl, ⟨.refl _⟩⟩
open CipherWitness in
/-- The premises on cipher trees hold on the heap, for a hashed salt of 128 + 96 bits and for a sent salt of 108 bits. -/
theorem cipher_met : (wide.Fine ∧ wide.blocks < card wide.Seed ∧ (∃ r κ, wide.co = .keyed r κ) ∧ wide.sent = .none ∧ card wide.Seed = 2 ^ 128 ∧ wide.h ≤ 2 ^ 10 ∧
      card wide.B ≤ 2 ^ 108 ∧ card (wide.A × wide.B) ≤ 2 ^ 224 ∧ wide.blocks ≤ 2 ^ 32 ∧ 2 ≤ wide.nb ∧ 2 ^ 256 ≤ card wide.Com) ∧
    narrow.Fine ∧ narrow.blocks < card narrow.Seed ∧ narrow.co = .fresh ∧ narrow.sent.isSome := by
  obtain ⟨a, b, c, d, e, f⟩ : wide.Fine ∧ wide.blocks = 270336 ∧ card wide.Seed = 2 ^ 128 ∧ wide.h = 2 ^ 10 ∧ 2 ≤ wide.nb ∧
    2 ^ 256 ≤ card wide.Com := premises _ _ _ _ ((Real.card_bits 96).trans_le (by norm_num)) (.keyed () 0) trivial _
  obtain ⟨a', b', c', -⟩ : narrow.Fine ∧ narrow.blocks = 270336 ∧ card narrow.Seed = 2 ^ 128 ∧ _ :=
    premises _ _ _ _ (Real.card_bits 108).le .fresh trivial _
  have s : card (wide.A × wide.B) = 2 ^ 224 := by
    rw [card_prod, show card wide.A = _ from Real.card_bits 128, show card wide.B = _ from Real.card_bits 96, ← pow_add]
  exact ⟨⟨a, by rw [b, c]; norm_num, ⟨_, _, rfl⟩, rfl, c, d.le, (Real.card_bits 96).trans_le (by norm_num), s.le, by rw [b]; norm_num, e, f⟩,
    a', by rw [b', c']; norm_num, rfl, rfl⟩
open CipherWitness in
/-- The premises on lifts hold for correlated trees with digests and for the cipher tree: a simulator with its guesses and its
count of calls, and a request that is served. -/
theorem lifts_met : (∃ K : Faker leanHash.ops, Nonempty (leanHash.ops.Tells K) ∧
      ∀ x, Law.Calls Qrom.all (leanHash.ops.keep K x) (nv leanHash.S leanHash.R)) ∧
    (∃ K : Faker wide.ops, Nonempty (wide.ops.Tells K) ∧ ∀ x, Law.Calls Qrom.all (wide.ops.keep K x) (nv wide.S wide.R)) ∧
    Wits.Valid (S := wide.S) (R := wide.R) (RG := fun _ : Long => Long)
      fun s => pure (if s = (1 : Math.Gf 128) then some (1, Real.say _) else .none) :=
  ⟨⟨leanHash.faker, ⟨hashedTells _ (leanHash.tells _ _)⟩, keepCalls.1 _⟩, ⟨wide.faker, ⟨hashedTells _ (.none _)⟩, cipherLifts.2 _⟩, tree_valid⟩
theorem player {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {P : Type} (s : R.St) :
    ∃ p : Asker (fun _ : Long => Long) (Pt.Ans (R := R) (X := X)) R.St Unit P Prop, Plays 1 1 1 1 1 p :=
  ⟨_, (foe_plays (.chi (Classical.arbitrary _)) (.one (Classical.arbitrary _)) s).2.2⟩
theorem onCipher (F : Ciphered) (s : F.R.St) : ∃ p : F.Player (fun _ : Long => Long) Prop, Plays 1 1 1 1 1 p :=
  haveI : ∀ z, Nonempty (Two F.Ans F.MoreAns z) := fun z => by
    rcases z with z | z | z
    exacts [inferInstanceAs (Nonempty (Pt.Ans z)), inferInstanceAs (Nonempty (F.A × F.B)), inferInstanceAs (Nonempty F.Seed)]
  ⟨_, (foe_plays (.inl (.chi (Classical.arbitrary _))) (.inl (.one (Classical.arbitrary _))) s).2.2⟩
open CipherWitness in
/-- The premises inside the games hold side by side: a steady side world, a request that is served, and a player with a query in
superposition, for correlated trees, at degree 2, for one hash of 137 bits and on the cipher. -/
theorem games_met : Math.Steady (Env.random fun _ : Long => unif Long) ∧
    (Wits.Valid (S := leanHash.S) (R := leanHash.R) (RG := fun _ : Long => Long) (fun _ => pure (some (1, (), fun _ _ => ()))) ∧
      ∃ p : Asker (fun _ : Long => Long) (Pt.Ans (R := leanHash.R) (X := leanHash.X)) Unit Unit (Proof leanHash.ops) Prop, Plays 1 1 1 1 1 p) ∧
    (Wits.Valid (S := chain2.S) (R := chain2.R) (RG := fun _ : Long => Long)
        (fun s => pure (if s = (1 : G.K) then some (1, (), fun _ _ => ()) else .none)) ∧
      ∃ p : Asker (fun _ : Long => Long) (Pt.Ans (R := chain2.R) (X := chain2.X)) G.K Unit (Proof chain2.ops) Prop, Plays 1 1 1 1 1 p) ∧
    (Wits.Valid (S := oneHash.S) (R := oneHash.R) (RG := fun _ : Long => Long)
        (fun s => pure (if s = (1 : Math.Gf 128) then some (1, Real.say _) else .none)) ∧
      ∃ p : Asker (fun _ : Long => Long) (Pt.Ans (R := oneHash.R) (X := oneHash.X)) oneHash.R.St Unit (Proof oneHash.ops) Prop, Plays 1 1 1 1 1 p) ∧
    Wits.Valid (S := wide.S) (R := wide.R) (RG := fun _ : Long => Long)
        (fun s => pure (if s = (1 : Math.Gf 128) then some (1, Real.say _) else .none)) ∧
      ∃ p : wide.Player (fun _ : Long => Long) Prop, Plays 1 1 1 1 1 p :=
  ⟨side_steady, ⟨valid, player (S := leanHash.S) ()⟩, ⟨gates_valid, player (S := chain2.S) (1 : G.K)⟩,
    ⟨tree_valid, player (S := oneHash.S) (1 : Math.Gf 128)⟩, tree_valid, onCipher wide (1 : Math.Gf 128)⟩

/-- What the simulator keeps of a proof has a member at each statement and counter. -/
theorem kept_met {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O)
    (x : R.St × R.Say) (i : Fin O.C.counters) : Nonempty (O.Kept F) := by
  obtain ⟨sent, -⟩ := (fixed F.blank O.nonce).support_nonempty
  obtain ⟨σ, -⟩ := (fixed F.blank (O.salt x.1 sent)).support_nonempty
  obtain ⟨plan, -⟩ := F.plan.support_nonempty
  obtain ⟨o, -⟩ := (F.opening 0).support_nonempty
  obtain ⟨d, -⟩ := (unif S.Draws).support_nonempty
  obtain ⟨left, -⟩ := (unif S.Left).support_nonempty
  obtain ⟨v, -⟩ := (fixed F.blank (O.look x σ 0 default d)).support_nonempty
  exact ⟨⟨x, sent, σ, plan, i, 0, o, d, left, v⟩⟩
end Vrf.Vole.QHide
