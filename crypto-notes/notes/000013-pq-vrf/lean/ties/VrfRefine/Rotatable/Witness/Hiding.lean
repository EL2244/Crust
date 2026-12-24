import VrfRefine.Rotatable.Witness.Games
import VrfRefine.Rotatable.Proof.Games.Encode
import Vrf.Nizk.Proof.Rom
import Vrf.Math.Planted
/-! # The claim on hiding has content -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Play Vrf.Nizk
variable {cap : ℕ}

/-- A client that orders one proof of knowledge and tests the reply. -/
def once (long : Bool) (sk : Octets) (f : Option Bytes → Prop) : Client cap := f <$> call (R := Two (Ans cap) fun _ => Option Bytes) (.inr (long, .key sk))
def isLabel : Pt → Bool | .label .. => true | _ => false
theorem quiet {α S W P K : Type} {rel : S → W → Prop} {Γ : System rel (Ans cap) P K} {p : Run cap α} (h : p.Calls isLabel 0) (u)
    (hu : ∀ z ∈ u.2.2, isLabel z.1 = false) : Leaves (fun r => ∀ z ∈ r.2.2.2, isLabel z.1 = false) ((Ask.own p).serve (Γ.simHost (RG := Nothing)) u) := by
  induction p generalizing u with
  | ret => exact hu
  | draw p k ih => exact fun b => ih b (h b) u hu
  | ask z k ih =>
    show Leaves _ (Prog.serve _ (call (Ask.hash z) >>= fun v => Ask.own (k v)) u)
    rw [serve_seq, serve_call, System.simHost, bind_map_left]
    refine Hop.leaves_bind (Hop.leaves_true _) fun v _ => ih v (by simpa using h.2 v) _ (List.forall_mem_cons.2 ⟨?_, hu⟩)
    have := h.1; revert this; cases isLabel z <;> simp
/-- Pin: such a client recovers nothing. -/
theorem recovers_none (h D t long sk f) : recovers D h t (once (cap := cap) long sk f) = 0 := by
  have q : (order (cap := cap) (long, .key sk)).Calls isLabel 0 := by
    refine Prog.Calls.map (.ite (Prog.Calls.map ?_) trivial)
    exact (zero_H rfl _).bind (b := 0) fun _ => Prog.Calls.map ((zero_H rfl _).bind (b := 0) fun _ =>
      (zero_H rfl _).bind (b := 0) fun _ => (zero_H rfl _).bind (b := 0) fun _ => trivial)
  rw [recovers, ← pr_rom, ← System.hit, System.hit_eq']
  refine pr_zero _ (leaves_map_iff.2 (leaves_mono (A := fun r => ∀ z ∈ r.2.2.2, isLabel z.1 = false) ?_ fun r k ⟨x, _, z, m, e⟩ => ?_))
  · rw [asker, once, via_map, via_call, serve_map, leaves_map_iff]
    dsimp only
    rw [if_neg (show ¬ Task.large D (.key sk) from id), serve_seq]
    refine Hop.leaves_bind (quiet q _ nofun) fun r k => ?_
    rcases r with ⟨_ | c, u⟩
    · exact k
    simp only [Option.elim_some, serve_map, serve_call, System.simHost, leaves_map_iff]
    split
    exacts [Hop.leaves_map _ fun _ => k, k]
  · obtain ⟨y, -, e⟩ := List.mem_flatMap.1 (List.mem_of_mem_take e)
    have := k z m
    obtain ⟨z, _⟩ := z
    rcases y with ⟨_, _ | _⟩
    · cases e
    · cases z <;> first | cases e | cases this
theorem salt_of {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L) (hl : F.ℓ % 8 = 0)
    {g : Table cap} {co s w b} (h : Vrf.Vole.val g (F.prove co s w) = some b) : F.item (number b) 7 1 = (co 0).val := by
  rw [Form.prove, val_map, Option.map_eq_some_iff] at h
  obtain ⟨π, h, rfl⟩ := h
  simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, e⟩ := h
  have fits := ((correct F co).some g _ _ _ _).1 (Option.isSome_of_eq_some (Ops.val_search g _ hy).2.2)
  rw [Vrf.Vole.Fits, count_copath] at fits
  have c : π.later.c = y.2.1 ∧ π.sent = co 0 := by
    subst e; simp only [Ops.draft, Chain.talk, val_bind, val_pure]; exact ⟨trivial, trivial⟩
  rw [encode_eq, number_le, item_mod F hl _ (by omega) one_lt_two, ← c.2]
  exact item_join F _ rfl (fields_fit F π.sent π.fix π.garbled π.opening π.hidden π.later.α (π.later.m1 :: List.ofFn π.later.msgs) π.later.a _
    π.later.ctr (congrArg (· + 1) List.length_ofFn) (c.1 ▸ fits)) 7 1 (by omega) one_lt_two
section
variable (F : Table cap → Ext) (hc : 2 ^ 25 ≤ cap) (hF : ∀ g, Computes (F g) g) (h : ∀ long, Builds long) (sk : Octets) (hs : sk.val.length = 32)
include hc hF h hs
/-- A reply has 3448 bytes, and the salt from byte 3428 on. -/
theorem replies (g) (s : List U8) (l : s.length = 2 ^ 15) : ∃ r, @proof (F g) (false, .key sk) s = ok r ∧
    r.elim (Stalls g) fun b => b.length = 3448 ∧ number ((b.drop 3428).take 16) = (coins (bytes s) 0).val := by
  refine ⟨_, proof_eq (X := F g) h (evaluates cap g _ · hc (hF g)) (proves cap g _ · hc (hF g)) (rotates cap g _ · hc (hF g)) _ s
    (l ▸ show 16 * 14 ≤ 2 ^ 15 by omega), ?_⟩
  obtain ⟨k, e⟩ : ∃ k, Vrf.Vole.val g (readSecret false (bytes sk.val)) = some k := by
    rw [readSecret, if_pos (by exact (Rust.bytes_length _).trans hs), val_map]; exact ⟨_, rfl⟩
  rw [reply, onSecret, val_bind, e, Option.elim_some]
  have := key_complete (g := g) keysExact (secret_facts e).1 (coins (bytes s))
  cases u : Vrf.Vole.val g (proveKey k _) with
  | none => rwa [u] at this
  | some b =>
    refine ⟨(prove_length _ u).trans (lookup_length g true (by omega)), (number_part ..).trans (Eq.trans ?_
      (salt_of (lookup false 0 true) (whole_bytes 1 0) u))⟩
    exact congrArg (field _ · _) (by decide : 8 * 3428 = (([(512, 11), (12, 312), (128, 4), (128, 0), (128, 8), (128, 106), (256, 11)] :
      List (ℕ × ℕ)).map fun y => y.1 * y.2).sum + 1 * 128)
/-- A test that only replies with the first coin c can meet has a bound below 2^-100. -/
theorem small (f : Option Bytes → Prop) (c : Word 128) (hf : ∀ r, f r → ∃ b ∈ r, b.length = 3448 → number ((b.drop 3428).take 16) = c.val) :
    simulated 0 h 1 (once (cap := cap) false sk f) + recovers 0 h 1 (once (cap := cap) false sk f) + leak 0 1 0 1 ≤ 1 / 2 ^ 100 := by
  obtain ⟨i, this⟩ := (hidden cap F hc hF h 0 1 (once false sk f) 0 1 (by omega) one_pos (lawCalls_map _ (Hop.calls_call _ le_rfl))
    (lawCalls_map _ (Hop.calls_call _ le_rfl))).2
  rw [recovers_none] at this ⊢
  have one g : -(1 / 2 ^ 128 : ℝ) ≤ -(Env.fixed g).Pr (serving 0 (F g) (once false sk f)) := by
    rw [serving, once, via_map, via_call]
    dsimp only
    rw [neg_le_neg_iff, if_neg (show ¬ Task.large 0 (.key sk) from id), Functor.map_map, Env.Pr, Env.law_map, Env.law_sample, ← mean_ind_true,
      mean_map]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_mono _ (g' := fun s => ind (coins (.ofFn s) 0 = c)) fun s _ => ?_).trans ?_)
    · refine ind_mono fun e => ?_
      obtain ⟨b, m, e⟩ := hf _ e
      obtain ⟨r, er, k⟩ := replies F hc hF h sk hs g (unbytes (.ofFn s)) ((Rust.unbytes_length _).trans (List.length_ofFn ..))
      rw [er, got_ok] at m
      rw [Option.mem_def.1 m, Option.elim_some, Rust.bytes_unbytes] at k
      exact Fin.ext (k.2.symm.trans (e k.1))
    · have := mean_map (unif (Fin (16 * 2048) → Fin 256)) (fun b (i : Fin 2048) => coins (.ofFn b) i) fun v => ind (v 0 = c)
      rw [unif_coins, mean_entry 0 fun y => ind (y = c), mean_guess] at this
      refine this.symm.le.trans ?_
      rw [Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; simp; norm_num
  have := (MeasureTheory.integral_mono (MeasureTheory.integrable_const _) i one).trans this
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at this
  have : leak 0 1 0 1 ≤ 1 / 2 ^ 102 := by simp only [leak, most, show 384 = 192 + 192 from rfl, pow_add]; norm_num
  have : (1 : ℝ) / 2 ^ 128 ≤ 1 / 2 ^ 101 := by norm_num
  linarith
/-- Control: a server that appends the secret key to its proofs is told apart. The bound at this test is small, and on tables
that do not stall each appended reply meets the test. -/
theorem appended : let f (r : Option Bytes) : Prop := ∃ b ∈ r, b.length = 3448 + 32
    simulated 0 h 1 (once (cap := cap) false sk f) + recovers 0 h 1 (once (cap := cap) false sk f) + leak 0 1 0 1 ≤ 1 / 2 ^ 100 ∧
    ∀ g, ¬ Stalls g → ∀ s : List U8, s.length = 2 ^ 15 → ∃ b, @proof (F g) (false, .key sk) s = ok (some b) ∧ f (some (b ++ bytes sk.val)) := by
  refine ⟨small F hc hF h sk hs _ 0 fun r ⟨b, m, e⟩ => ⟨b, m, fun e' => by omega⟩, fun g st s l => ?_⟩
  obtain ⟨_ | b, e, k⟩ := replies F hc hF h sk hs g s l
  exacts [(st k).elim, ⟨b, e, _, rfl, by rw [List.length_append, k.1, Rust.bytes_length, hs]⟩]
/-- Control: so is a server that writes the 16 bytes of the key over the salt, which keeps the length. -/
theorem overwritten : let f (r : Option Bytes) : Prop := ∃ b ∈ r, (b.drop 3428).take 16 = (bytes sk.val).take 16
    simulated 0 h 1 (once (cap := cap) false sk f) + recovers 0 h 1 (once (cap := cap) false sk f) + leak 0 1 0 1 ≤ 1 / 2 ^ 100 ∧
    ∀ g, ¬ Stalls g → ∀ s : List U8, s.length = 2 ^ 15 → ∃ b, @proof (F g) (false, .key sk) s = ok (some b) ∧
      let b' := b.take 3428 ++ ((bytes sk.val).take 16 ++ b.drop 3444); b'.length = b.length ∧ f (some b') := by
  have l16 : ((bytes sk.val).take 16).length = 16 := by simp [hs]
  refine ⟨small F hc hF h sk hs _ ⟨_, (number_lt ((bytes sk.val).take 16)).trans_eq (by rw [l16])⟩ fun r ⟨b, m, e⟩ => ⟨b, m, fun _ => congrArg number e⟩,
    fun g st s l => ?_⟩
  obtain ⟨_ | b, e, k⟩ := replies F hc hF h sk hs g s l
  · exact (st k).elim
  refine ⟨b, e, by simp only [List.length_append, l16, List.length_take, List.length_drop, k.1]; rfl, _, rfl, ?_⟩
  rw [List.drop_left' (by rw [List.length_take, k.1]; rfl), List.take_left' l16]
end
end VrfRefine.Rotatable.Witness
