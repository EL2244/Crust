import Vrf.Hash.KeyGen.Main
import Vrf.Hash.Statement.Schemes
/-! # The Merkle table is in the class -/
noncomputable section
namespace Vrf.Hash.KeyGen.Merkle
open Classical Common Vrf.Core Vrf.Bounds Function
variable {X Msg α : Type} (e : Point Table.Key Half Msg ↪ X) (h : ℕ)

open Table (scheme)
variable {e h}
theorem can_iff {H : X → Node} {p : Prog X (fun _ => Node) α} {u a : α} (r : (Sim.fixed H).rel p u) : Can H p a ↔ a = u := by
  unfold Can; rw [show fixed H p = .pure u from r]; exact PMF.mem_support_pure_iff ..
theorem complete (x Q) : Complete (scheme e h) x () Q := by
  intro H pk k₀ i k b hi hg hr hb
  have o : ∀ p, (Sim.fixed H).rel (oracle e p) (H (e p)) := fun _ => rfl
  obtain rfl : k = k₀ := by
    clear hb hi
    induction i generalizing k with
    | zero => exact can_pure.1 hr
    | succ i ih =>
      obtain ⟨k', h1, h2⟩ := can_bind.1 hr; obtain ⟨r, h3, rfl⟩ := can_map.1 h2; obtain ⟨y, -, rfl⟩ := can_map.1 h3
      exact ih _ h1
  obtain ⟨s, -, hg⟩ := can_bind.1 hg; obtain ⟨pk', h1, h2⟩ := can_bind.1 hg; cases can_pure.1 h2
  obtain ⟨y, h3', hb1⟩ := can_bind.1 hb; obtain ⟨y, h3, rfl⟩ := can_map.1 h3'
  obtain ⟨r, h4', hb2⟩ := can_bind.1 hb1; obtain ⟨π, h4, rfl⟩ := can_map.1 h4'
  obtain ⟨v, h5, rfl⟩ := can_map.1 hb2
  rw [(can_iff (Table.sim_verify _ o ..)).1 h5, (can_iff (Table.sim_prove _ o ..)).1 h4, (can_iff (Table.sim_eval _ o ..)).1 h3,
    (can_iff (Table.sim_key _ o ..)).1 h1, Table.verify_prove]
  simp

/-- A program's table holds the points of its log. -/
def logs {P : Type} (e : P ↪ X) (H : X → Node) : Sim (Prog X fun _ => Node) (Log P) where
  rel p u := ∀ L r, Table.Fits L H → Can H (from' p L) r →
    r.1 = u.1 ∧ r.2.Fits H ∧ Le L r.2 ∧ ∀ z ∈ u.2, r.2 (e z) = some (H (e z))
  pure _ L r f c := by cases can_pure.1 c; exact ⟨rfl, f, .refl _, fun _ h => nomatch h⟩
  bind := fun {_ _ p p' f f'} h k L r t c => by
    rw [from', Prog.bind_eq, Prog.serve_bind] at c
    obtain ⟨r₁, c1, c2⟩ := can_bind.1 c
    obtain ⟨a1, a2, a3, a4⟩ := h L r₁ t c1
    obtain ⟨b1, b2, b3, b4⟩ := k r₁.1 _ r a2 c2
    rw [a1] at b1 b4
    exact ⟨b1, b2, a3.trans b3, fun z hz => (List.mem_append.1 hz).elim (fun m => b3 _ _ (a4 z m)) (b4 z)⟩
theorem logs_oracle {P : Type} {e : P ↪ X} (H : X → Node) (p) :
    (logs e H).rel (oracle e p) (Hash.noted (fun p => H (e p)) p) := fun L r f c => by
  cases (PMF.mem_support_pure_iff ..).1 c
  refine ⟨rfl, fun z y a => ?_, le_update ?_, fun z hz => by cases List.mem_singleton.1 hz; simp⟩
  · by_cases b : z = e p
    · subst b; simpa using a
    · exact f z y (by simpa [b] using a)
  · cases a : L (e p) with
    | none => exact .inl rfl
    | some y => exact .inr (by rw [f _ _ a])
theorem accepted {H : X → Node} {pk z π y V} (c : Can H (noted ((scheme e h).verify pk z π)) (some y, V)) :
    π.2.length = h ∧ (Table.root (Hash.noted fun p => H (e p)) h pk z.1 π).1 = pk.root ∧ y = H (e (.output pk (ix z.1) (ix 1) π.1 z.2)) ∧
    V.Fits H ∧ ∀ w ∈ (Table.root (Hash.noted fun p => H (e p)) h pk z.1 π).2, V (e w) = some (H (e w)) := by
  obtain ⟨a1, a2, -, a4⟩ := Table.sim_verify (logs e H) (logs_oracle H) h pk z.1 z.2 π (fun _ => none) _ (fun _ _ h => nomatch h) c
  rw [show (Table.verify _ h pk z.1 z.2 π : Log _ _).1 = _ from Table.sim_verify (Sim.value _) (fun _ => rfl) h .., Table.verify_eq] at a1
  split at a1
  · next o =>
    have o := (Table.opens_iff ..).1 o
    refine ⟨o.1, (Table.root_noted ..).trans o.2, Option.some.inj a1, a2, fun w hw => a4 w (List.mem_append_left _ ?_)⟩
    rw [Table.opens, if_pos o.1]; exact List.mem_append_left _ hw
  · cases a1
theorem bound : CollisionBound (scheme e h) fun _ y => y := by
  intro H pk k z π π' y y' V V' _ c c' n
  obtain ⟨a1, a2, a3, a4, a5⟩ := accepted c
  obtain ⟨b1, b2, b3, b4, b5⟩ := accepted c'
  obtain ⟨w, -, ⟨w1, w2⟩, m, m'⟩ := (Table.meet_root _ h pk z.1 (a1.trans b1.symm)).collides (a2.trans b2.symm)
    fun c => n (by rw [a3, b3, c])
  refine ⟨e w.1, e w.2, _, _, fun c => w1 (e.injective c), le_union_left _ _ _ _ (a5 _ m), ?_, w2⟩
  cases c : V (e w.2) with
  | none => simp [Table.union, c, b5 _ m']
  | some u => simp [Table.union, c, a4 _ _ c]

theorem asks_oracle (p) : Asks (oracle e p) 1 := .call_one _
theorem asks_node {leaf : ℕ → Prog X (fun _ => Node) Node} (hl : ∀ c, Asks (leaf c) 2) (l i) :
    Asks (node (Table.par (oracle e)) leaf l i) (3 * 2 ^ l - 1) := by
  induction l generalizing i with
  | zero => exact hl i
  | succ l ih => exact (ih _).bind_le (fun _ => (ih _).bind fun _ => asks_oracle _) (by have := Nat.one_le_two_pow (n := l); omega)
theorem asks_climb (l c x p) : Asks (climb (Table.par (oracle e)) l c x p) p.length := by
  induction p generalizing l c x with
  | nil => trivial
  | cons s p ih =>
    rw [climb]; refine Prog.Calls.bind_le (a := 1) ?_ (fun _ => ih ..) (Nat.add_comm ..).le
    split <;> exact asks_oracle _
theorem asks_secret (s c) : Asks (Table.secret (oracle e) s c) 1 := by unfold Table.secret; exact (asks_oracle _).map
theorem asks_leaf (s t c) : Asks (Table.leaf (oracle e) s t c) 2 := by
  unfold Table.leaf; exact (asks_secret ..).bind fun _ => asks_oracle _
theorem asks_siblings (s t c n) : Asks (siblings (Table.par (oracle e)) (Table.leaf (oracle e) s t) n c) (3 * 2 ^ n - 3) := by
  unfold siblings
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil]
    exact ih.bind_le (fun _ => ((asks_node (asks_leaf s t) ..).bind fun _ => Prog.Calls.bind (.pure _ 0) fun _ => .pure _ 0).bind
      fun _ => .pure _ 0) (by have := Nat.one_le_two_pow (n := n); omega)
theorem asks_key (s) : Asks (Table.key (oracle e) h s) (3 * 2 ^ h) := by
  unfold Table.key
  exact (asks_oracle _).bind_le (fun _ => (asks_node (asks_leaf s _) ..).bind fun _ => .pure _ 0)
    (by have := Nat.one_le_two_pow (n := h); omega)
theorem counts : Counts (scheme e h) () (3 * 2 ^ h) (3 * 2 ^ h) (h + 2) := by
  have := Nat.one_le_two_pow (n := h)
  refine ⟨fun s => (asks_key s).bind (b := 0) fun _ => trivial, fun _ _ _ => .map ?_, fun _ _ _ => .map ?_, fun pk z π => ?_⟩
  · unfold Table.eval; exact (asks_secret ..).bind_le (fun _ => asks_oracle _) (by omega)
  · unfold Table.prove; exact (asks_secret ..).bind_le (fun _ => (asks_siblings ..).bind fun _ => .pure _ 0) (by omega)
  show Asks (Table.opens .. >>= _) _
  refine Prog.Calls.bind (a := h + 1) (b := 1) ?_ fun _ => .ite (asks_oracle _).map (.pure _ 1)
  unfold Table.opens Table.root
  split
  · exact ((asks_oracle _).bind fun _ => asks_climb ..).bind_le (fun _ => .pure _ 0) (by omega)
  · trivial
def plain : Sim (Prog X fun _ => Node) Id := { rel p _ := NoDraw p, pure _ := trivial, bind h k := Hop.noDraw_bind h k }
theorem card_node : Fintype.card Node = 2 ^ 256 := by simp [Node, Str]
theorem sees : ∃ C, Sees (scheme e h) C (256 + 3 * 2 ^ h * 256) :=
  bits (scheme e h) (unif Node) (fun s => Table.key (oracle e) h s >>= fun pk => pure (pk, s)) 256 256 _ rfl
    (fun s => ⟨Hop.noDraw_bind (Table.sim_key plain (H := oracle e) (H' := fun _ => s) (fun _ _ => trivial) h s) fun _ => trivial,
      (asks_key s).bind (b := 0) fun _ => trivial⟩) card_node.le fun _ => card_node.le
theorem spread (y : Node) : mass (unif Node) {u | u = y} ≤ 1 / 2 ^ 256 := by
  rw [mass, ← mean_ind, mean_ind_eq, unif_apply, card_node, ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
theorem Sees.nonempty {P Y} {S : Scheme P Y} {C σ} (h : Sees S C σ) (H : Oracle P Y) : C.Nonempty :=
  (can_some H (noted S.keygen)).imp fun c => h.1 H c
/-- **The table is in the class,** on any inputs of which none opens a later one. -/
theorem inClass (x shows Q) (f : ∀ j i, j < i → i < Q → x j ≠ x i ∧ ¬ shows (x j) (x i)) : ∃ C, C.Nonempty ∧
    InClass (scheme e h) x () (fun _ => unif Node) shows C (fun _ y => y) (1 / 2 ^ 256) Q (3 * 2 ^ h) (3 * 2 ^ h) (h + 2)
      (256 + 3 * 2 ^ h * 256) :=
  sees.imp fun _ s => ⟨Sees.nonempty s fun _ _ => 0, complete _ _, bound, s, counts, f, fun _ _ _ _ => spread _, by positivity⟩
/-- All 2^h slots are such inputs, where a proof opens its slot on all messages. There are fewer than 2σ of them. -/
theorem slots (m : Msg) : ∃ x : ℕ → Fin (2 ^ h) × Msg, (∀ j i, j < i → i < 2 ^ h → x j ≠ x i ∧ ¬ (x i).1 = (x j).1) ∧
    2 ^ h < 2 * (256 + 3 * 2 ^ h * 256) := by
  refine ⟨fun i => (Fin.ofNat _ i, m), fun j i a b => ?_, by omega⟩
  have : Fin.ofNat (2 ^ h) i ≠ Fin.ofNat _ j := fun c => by
    have := congrArg Fin.val c; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt (a.trans b)] at this; omega
  exact ⟨fun c => this (congrArg Prod.fst c).symm, this⟩
theorem le_pow {a b c : ℕ} (h : a ≤ 2 ^ b) (k : b ≤ c) : a ≤ 2 ^ c := h.trans (Nat.pow_le_pow_right two_pos k)
/-- The premises of the claim with figures hold for 2^20 slots, when each message counts as a new input. -/
theorem figures : ∃ C, C.Nonempty ∧ InClass (scheme (.refl (Point Table.Key Half ℕ)) 20) (fun i => (0, i)) () (fun _ => unif Node)
    (fun _ _ => False) C (fun _ y => y) (1 / 2 ^ 256) (2 ^ 31) (2 ^ 22) (2 ^ 22) (2 ^ 22) (2 ^ 30) := by
  obtain ⟨C, n, c⟩ := inClass (e := .refl (Point Table.Key Half ℕ)) (h := 20) (fun i => (0, i)) (fun _ _ => False) (2 ^ 31)
    fun j i a _ => ⟨fun c => a.ne (congrArg Prod.snd c), id⟩
  obtain ⟨k1, k2, k3, k4⟩ := c.counts
  exact ⟨C, n, { c with
    sees := ⟨c.sees.1, le_pow c.sees.2 (by norm_num)⟩
    counts := ⟨k1.mono (by norm_num), fun _ _ _ => (k2 ..).mono (by norm_num), fun _ _ _ => (k3 ..).mono (by norm_num),
      fun _ _ _ => (k4 ..).mono (by norm_num)⟩ }⟩
end Vrf.Hash.KeyGen.Merkle
