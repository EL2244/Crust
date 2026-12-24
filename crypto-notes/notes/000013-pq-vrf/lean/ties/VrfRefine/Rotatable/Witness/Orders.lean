import VrfRefine.Rotatable.Witness.Hiding
/-! # The control on hiding, for all kinds of order -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Play Vrf.Nizk
variable {cap : ℕ}

/-- A client that places one order and tests the reply. -/
def single (o : Order) (f : Option Bytes → Prop) : Client cap := f <$> call (R := Two (Ans cap) fun _ => Option Bytes) (.inr o)
theorem quiet_secret (long b) : (readSecret (cap := cap) long b).Calls isLabel 0 :=
  .ite (Prog.Calls.map ((zero_H rfl _).bind (b := 0) fun _ => Prog.Calls.map ((zero_H rfl _).bind (b := 0) fun _ =>
    (zero_H rfl _).bind (b := 0) fun _ => (zero_H rfl _).bind (b := 0) fun _ => trivial))) trivial
theorem quiet_inputs (l : List Octets) : (l.mapM fun x => input (cap := cap) (bytes x.val)).Calls isLabel 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (Prog.Calls.map (zero_H rfl _)).bind (b := 0) fun _ => ih.bind (b := 0) fun _ => trivial
theorem quiet_order : ∀ o, (order (cap := cap) o).Calls isLabel 0
  | (_, .key _) => Prog.Calls.map (quiet_secret ..)
  | (_, .labels ..) => (quiet_secret ..).bind (b := 0) fun _ => (quiet_inputs _).bind (b := 0) fun _ => trivial
  | (_, .rotation ..) => (quiet_secret ..).bind (b := 0) fun _ => (quiet_secret ..).bind (b := 0) fun _ => trivial
theorem single_recovers (h D t o f) (n : ¬ o.2.large D) : recovers D h t (single (cap := cap) o f) = 0 := by
  rw [recovers, ← pr_rom, ← System.hit, System.hit_eq']
  refine pr_zero _ (leaves_map_iff.2 (leaves_mono (A := fun r => ∀ z ∈ r.2.2.2, isLabel z.1 = false) ?_ fun r k ⟨x, _, z, m, e⟩ => ?_))
  · rw [asker, single, via_map, via_call, serve_map, leaves_map_iff]
    dsimp only
    rw [if_neg n, serve_seq]
    refine Hop.leaves_bind (quiet (quiet_order o) _ nofun) fun r k => ?_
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
/-- The length of the proof for an order. -/
def width : Order → ℕ
  | (long, .key _) => stringBits long / 8 * 11 + 2744
  | (long, .labels _ xs) => stringBits long / 8 * 11 + 2744 + 480 * xs.val.length
  | (long, .rotation _ _ y _) => 2 * stringBits long / 8 * 11 + 55 * (24 * (2 * (15 + (y.val.length.log2 - 15)) + 21)) + 2744
theorem of_secret {g : Table cap} {long sk k b} (e : Vrf.Vole.val g (onSecret long sk k) = some b) : ∃ p, Vrf.Vole.val g (k p) = some b := by
  rw [onSecret, val_bind] at e
  cases u : Vrf.Vole.val g (readSecret long (bytes sk.val)) <;> rw [u] at e
  exacts [(nomatch e), ⟨_, e⟩]
theorem reply_width {g : Table cap} (h) : ∀ o c b, Vrf.Vole.val g (reply h o c) = some b → b.length = width o
  | (_, .key _), _, _, e => have ⟨_, e⟩ := of_secret e; (prove_length _ e).trans (lookup_length g true (by omega))
  | (long, .labels _ xs), _, _, e => by
    obtain ⟨k, e⟩ := of_secret e
    simp only [proveLabels, val_bind, val_map] at e
    split at e
    · next n =>
      rw [Option.map_eq_some_iff] at e
      obtain ⟨b, eb, rfl⟩ := e
      rw [List.length_append, prove_length _ eb, lookup_length g _ n, List.length_flatMap, width]
      simp only [le_length, List.map_const', List.sum_replicate, List.length_ofFn, smul_eq_mul]; omega
    · cases e
  | (long, .rotation _ _ y y'), _, _, e => by
    obtain ⟨k, e⟩ := of_secret e
    obtain ⟨k', e⟩ := of_secret e
    split at e
    · unfold proveRotation sized at e; dsimp only at e
      split at e
      · next n => rw [prove_length _ e, shard_length _ n.2.1 g, List.length_map, width, span]
      · cases e
    · cases e
/-- Control: for each order within the limits, a server that appends anything to its proofs is told apart. -/
theorem appended_any (F : Table cap → Ext) (hc : 2 ^ 25 ≤ cap) (hF : ∀ g, Computes (F g) g) (h D) (hD : D ≤ 2 ^ 16) (o : Order)
    (n : ¬ o.2.large D) : let f (r : Option Bytes) : Prop := ∃ b ∈ r, b.length ≠ width o
    simulated D h 1 (single (cap := cap) o f) + recovers D h 1 (single (cap := cap) o f) + leak D 1 0 1 ≤ 1 / 2 ^ 96 ∧
    ∀ g (s : List U8) b k, s.length = 2 ^ 15 → @proof (F g) o s = ok (some b) → k ≠ [] → f (some (b ++ k)) := by
  intro f
  have run g (s : List U8) (l : s.length = 2 ^ 15) b (e : @proof (F g) o s = ok (some b)) : b.length = width o := by
    have := takes_le n
    rw [proof_eq (X := F g) h (evaluates cap g _ · hc (hF g)) (proves cap g _ · hc (hF g)) (rotates cap g _ · hc (hF g)) o s (by omega)] at e
    exact reply_width h o _ b (Result.ok_injective e)
  refine ⟨?_, fun g s b k l e ne => ⟨_, rfl, ?_⟩⟩
  · have := (hidden cap F hc hF h D 1 (single o f) 0 1 hD one_pos (lawCalls_map _ (Hop.calls_call _ le_rfl))
      (lawCalls_map _ (Hop.calls_call _ le_rfl))).2.2
    rw [single_recovers _ _ _ _ _ n] at this ⊢
    rw [show (fun g => -(Env.fixed g).Pr (serving D (F g) (single o f))) = fun _ => 0 from funext fun g => neg_eq_zero.2 (pr_zero _ (by
      rw [serving, single, via_map, via_call]
      dsimp only
      rw [if_neg n, Functor.map_map]
      refine Hop.leaves_map _ fun s ⟨b, m, e⟩ => e (run g (unbytes (.ofFn s)) ((Rust.unbytes_length _).trans (List.length_ofFn ..)) b ?_)
      have := takes_le n
      have er := proof_eq (X := F g) h (evaluates cap g _ · hc (hF g)) (proves cap g _ · hc (hF g)) (rotates cap g _ · hc (hF g)) o
        (unbytes (.ofFn s)) (by rw [Rust.unbytes_length, List.length_ofFn]; omega)
      rw [er, got_ok] at m
      rw [er, Option.mem_def.1 m])), MeasureTheory.integral_zero] at this
    have : leak D 1 0 1 ≤ 1 / 2 ^ 97 := by
      have d : ((D + 8 + 2 * most D : ℕ) : ℝ) ≤ 2 ^ 29 := by exact_mod_cast show D + 8 + 2 * most D ≤ 2 ^ 29 by rw [most]; omega
      have d0 : (0 : ℝ) ≤ (D + 8 + 2 * most D : ℕ) := by positivity
      simp only [leak, show 384 = 192 + 192 from rfl, pow_add]
      generalize ((D + 8 + 2 * most D : ℕ) : ℝ) = x at *
      have : x ^ 2 ≤ (2 ^ 29) ^ 2 := by gcongr
      norm_num at *; linarith
    linarith
  · have := List.length_pos_of_ne_nil ne
    rw [List.length_append, run g s l b e]; omega
end VrfRefine.Rotatable.Witness
