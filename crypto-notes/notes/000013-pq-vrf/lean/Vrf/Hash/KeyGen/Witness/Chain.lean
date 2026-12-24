import Vrf.Hash.KeyGen.Witness.Table
import Vrf.Hash.Proof.Cost
/-! # The chain tree is in the class, on positions used in order -/
noncomputable section
namespace Vrf.Hash.KeyGen.Chain
open Classical Common Vrf.Core Vrf.Bounds Function ChainTree
open Merkle (can_iff logs logs_oracle plain card_node)
variable {X Msg : Type} {e : Point Node Node Msg ↪ X} {s : Shape}

theorem complete (x Q) : Complete (scheme e s) x () Q := by
  intro H pk k₀ i k b hi hg hr hb
  have o : ∀ p, (Sim.fixed H).rel (oracle e p) (H (e p)) := fun _ => rfl
  obtain rfl : k = k₀ := by
    clear hb hi
    induction i generalizing k with
    | zero => exact can_pure.1 hr
    | succ i ih =>
      obtain ⟨k', h1, h2⟩ := can_bind.1 hr; obtain ⟨r, h3, rfl⟩ := can_map.1 h2; obtain ⟨y, -, rfl⟩ := can_map.1 h3
      exact ih _ h1
  obtain ⟨z, -, hg⟩ := can_bind.1 hg; obtain ⟨pk', h1, h2⟩ := can_bind.1 hg; cases can_pure.1 h2
  obtain ⟨y, h3', hb1⟩ := can_bind.1 hb; obtain ⟨y, h3, rfl⟩ := can_map.1 h3'
  obtain ⟨r, h4', hb2⟩ := can_bind.1 hb1; obtain ⟨π, h4, rfl⟩ := can_map.1 h4'
  obtain ⟨v, h5, rfl⟩ := can_map.1 hb2
  rw [(can_iff (sim_verify _ o ..)).1 h5, (can_iff (sim_prove _ o ..)).1 h4, (can_iff (sim_eval _ o ..)).1 h3,
    (can_iff (sim_key _ o ..)).1 h1, verify_prove]
  simp
theorem accepted {H : X → Node} {pk z π y V} (c : Can H (noted ((scheme e s).verify pk z π)) (some y, V)) :
    π.2.length = s.h ∧ (root (Hash.noted fun p => H (e p)) s z.1 π).1 = pk ∧ y = output (M := Id) (fun p => H (e p)) s pk z.1 π.1 z.2 ∧
    V.Fits H ∧ ∀ w ∈ (root (Hash.noted fun p => H (e p)) s z.1 π).2, V (e w) = some (H (e w)) := by
  obtain ⟨a1, a2, -, a4⟩ := sim_verify (logs e H) (logs_oracle H) s pk z.1 z.2 π (fun _ => none) _ (fun _ _ h => nomatch h) c
  rw [show (verify _ s pk z.1 z.2 π : Log _ _).1 = _ from sim_verify (Sim.value _) (fun _ => rfl) s .., verify_eq] at a1
  split at a1
  · next o =>
    have o := (opens_iff ..).1 o
    refine ⟨o.1, (root_noted ..).trans o.2, Option.some.inj a1, a2, fun w hw => a4 w (List.mem_append_left _ ?_)⟩
    rw [opens, if_pos o.1]; exact List.mem_append_left _ hw
  · cases a1
theorem bound : CollisionBound (scheme e s) fun _ y => y := by
  intro H pk k z π π' y y' V V' _ c c' n
  obtain ⟨a1, a2, a3, a4, a5⟩ := accepted c
  obtain ⟨b1, b2, b3, b4, b5⟩ := accepted c'
  obtain ⟨w, -, ⟨w1, w2⟩, m, m'⟩ := (meet_root _ s z.1 (a1.trans b1.symm)).collides (a2.trans b2.symm)
    fun c => n (by rw [a3, b3, c])
  refine ⟨e w.1, e w.2, _, _, fun c => w1 (e.injective c), le_union_left _ _ _ _ (a5 _ m), ?_, w2⟩
  cases c : V (e w.2) with
  | none => simp [Table.union, c, b5 _ m']
  | some u => simp [Table.union, c, a4 _ _ c]

def asks (X : Type) : Hash.Cost (Prog X fun _ => Node) := ⟨fun p n => Asks p n, fun _ => .pure _ 0, Prog.Calls.bind, Prog.Calls.mono⟩
theorem one (p) : (asks X).le (oracle e p) 1 := show Asks (oracle e p) 1 from .call_one _
theorem asks_secret (z c j) : (asks X).le (secret (oracle e) s z c j) (s.L + 1) :=
  (asks X).mono ((asks X).bind (one _) fun _ => (asks X).walk (fun _ _ => one _) ..) (by omega)
theorem asks_key (z) : Asks (key (oracle e) s z) ((s.L + 2) * 2 ^ s.h) :=
  (asks X).mono ((asks X).node (fun _ _ _ _ => one _) (fun _ => asks_secret ..) ..) (by rw [add_mul _ 2, add_mul]; omega)
theorem counts : Counts (scheme e s) () ((s.L + 2) * 2 ^ s.h) ((s.L + 2) * 2 ^ s.h) (s.L + s.h + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ s.h = n + 1 := ⟨2 ^ s.h - 1, by have := Nat.two_pow_pos s.h; omega⟩
  refine ⟨fun z => (asks_key z).bind (b := 0) fun _ => trivial, fun _ k z => .map ?_, fun _ k z => .map ?_, fun pk z π => ?_⟩
  · unfold ChainTree.eval
    exact (asks X).mono ((asks X).bind (asks_secret k z.1.1 (z.1.2 + 1)) fun _ => one _) (by rw [hn]; nlinarith)
  · unfold ChainTree.prove
    exact (asks X).mono ((asks X).bind (asks_secret k z.1.1 (z.1.2 + 1)) fun _ => (asks X).bind_pure
      ((asks X).siblings (fun _ _ _ _ => one _) (fun _ => asks_secret ..) ..)) (by rw [hn, Nat.add_sub_cancel]; nlinarith)
  show Asks (opens .. >>= _) _
  refine Prog.Calls.bind (a := s.L + s.h) (b := 1) ?_ fun _ => .ite (Prog.Calls.map (.call_one _)) (.pure _ 1)
  unfold opens root
  split
  · exact (asks X).mono ((asks X).bind_pure ((asks X).bind ((asks X).walk (fun _ _ => one _) (z.1.2 + 1) π.1) fun y =>
      (asks X).climb (par := par (oracle e)) (fun _ _ _ _ => one _) 0 z.1.1 y π.2)) (by have := z.1.2.2; omega)
  · trivial
theorem sees : ∃ C, Sees (scheme e s) C (256 + (s.L + 2) * 2 ^ s.h * 256) :=
  bits (scheme e s) (unif Node) (fun z => key (oracle e) s z >>= fun pk => pure (pk, z)) 256 256 _ rfl
    (fun z => ⟨Hop.noDraw_bind (sim_key plain (H := oracle e) (H' := fun _ => z) (fun _ _ => trivial) s z) fun _ => trivial,
      (asks_key z).bind (b := 0) fun _ => trivial⟩) card_node.le fun _ => card_node.le
/-- **The chain tree is in the class,** on any inputs of which none opens a later one. -/
theorem inClass (x shows Q) (f : ∀ j i, j < i → i < Q → x j ≠ x i ∧ ¬ shows (x j) (x i)) : ∃ C, C.Nonempty ∧
    InClass (scheme e s) x () (fun _ => unif Node) shows C (fun _ y => y) (1 / 2 ^ 256) Q ((s.L + 2) * 2 ^ s.h) ((s.L + 2) * 2 ^ s.h)
      (s.L + s.h + 1) (256 + (s.L + 2) * 2 ^ s.h * 256) :=
  sees.imp fun _ c => ⟨Merkle.Sees.nonempty c fun _ _ => 0, complete _ _, bound, c, counts, f,
    fun _ _ _ _ => Merkle.spread _, by positivity⟩
/-- The L positions of a chain, in order, are such inputs, although each opens all earlier ones. -/
theorem inOrder (c : Fin (2 ^ s.h)) (m : Msg) : ∃ x : ℕ → s.Pos × Msg, ∀ j i, j < i → i < s.L →
    (x j ≠ x i ∧ ¬ (users e s 1).shows (x j) (x i)) ∧ (users e s 1).shows (x i) (x j) := by
  have : NeZero s.L := ⟨s.hL.1.ne'⟩
  refine ⟨fun i => ((c, Fin.ofNat _ i), m), fun j i a b => ?_⟩
  have : Fin.ofNat s.L j < Fin.ofNat _ i := by
    rw [Fin.lt_def]; simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt (a.trans b)]
  exact ⟨⟨fun h => this.ne (congrArg (·.1.2) h), fun h => this.not_ge h.2⟩, rfl, this.le⟩
/-- A key has fewer than 2σ positions. -/
theorem few (s : Shape) : Fintype.card s.Pos < 2 * (256 + (s.L + 2) * 2 ^ s.h * 256) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.zero_le (2 ^ s.h * s.L), Nat.zero_le (2 ^ s.h)]
end Vrf.Hash.KeyGen.Chain
