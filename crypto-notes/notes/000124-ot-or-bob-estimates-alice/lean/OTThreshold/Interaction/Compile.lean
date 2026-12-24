import OTThreshold.Background.Executions
import OTThreshold.Interaction.Coins
import OTThreshold.Interaction.Talks

/-! # Conversations are the same as PPT protocols

Every conversation is carried out by a PPT protocol, in which an exchange takes two messages: Alice's and then Bob's.
Conversely, a PPT protocol is a conversation in which the parties are silent by turns. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

/-! ## Transcripts -/

/-- The messages `f 0, g 0, f 1, g 1, …`, written as strings. -/
def inTurn (f g : ℕ → Tree) (k : ℕ) : Message := encode (if k % 2 = 0 then f (k / 2) else g (k / 2))

/-- The first `k` of these messages. -/
def transcript (f g : ℕ → Tree) (k : ℕ) : List Message := .ofFn (before (inTurn f g) k)

section
variable {γ : Type} {c : γ → Tree} {f g : γ → ℕ → Tree} {k l : γ → ℕ}

theorem ptime_transcript (h : PTime c fun x => (before (f x) (k x), before (g x) (k x))) :
    PTime c fun x => transcript (f x) (g x) (2 * k x) := by
  have hk : PTime c k := .of_listed_fin h.fst.listed
  have entry {m : γ → ℕ → Tree} (hm : PTime c fun x => before (m x) (k x)) :
      PTime (ext c fun x => Fin (2 * k x)) fun p => m p.1 (p.2 / 2) :=
    ptime_entry (m := fun p : Σ x, Fin (2 * k x) => m p.1) hm.weaken (by ptime) fun p => Nat.div_lt_of_lt_mul p.2.2
  exact .ofFn (by ptime) (PTime.ite (by ptime) (entry h.fst) (entry h.snd)).encode

theorem ptime_of_transcript (h : PTime c fun x => transcript (f x) (g x) (k x)) (half : ∀ x, k x / 2 = l x) :
    PTime c fun x => (before (f x) (l x), before (g x) (l x)) := by
  obtain rfl := funext half
  replace h := ptime_of_ofFn h
  have hk : PTime c k := .of_listed_fin h.listed
  have entry (i : ℕ) (hi : i < 2) : PTime (ext c fun x => Fin (k x / 2)) fun p => inTurn (f p.1) (g p.1) (2 * p.2 + i) :=
    ptime_entry (m := fun p : Σ x, Fin (k x / 2) => inTurn (f p.1) (g p.1)) h.weaken (by ptime) fun p => by omega
  exact .pair (.lam (by ptime) (.of_encode ((entry 0 two_pos).congr fun p => by simp [inTurn, before])))
    (.lam (by ptime) (.of_encode ((entry 1 one_lt_two).congr fun p => by simp [inTurn, before, Nat.mul_add_div])))

end

/-! ## From a conversation to a protocol -/

variable {A B C T : ℕ → Type} [∀ κ, Coded (A κ)] [∀ κ, Coded (B κ)] [∀ κ, Coded (C κ)] [∀ κ, Coded (T κ)] {I J X Y : Type}
  [Coded I] [Coded J] [Coded X] [Coded Y] {R : ℕ → ℕ}

/-- Messages that are computed from short data are short. -/
theorem exists_length_le {t : (Σ κ, A κ) → List Message} (h : PTime (ext enc A) t) (hA : Bounded enc A) :
    ∃ c, ∀ ω, ∀ m ∈ t ω, m.length ≤ ω.1 ^ c + c := by
  obtain ⟨b, hb, le⟩ := h.size.exists_forall_le hA
  obtain ⟨c, hc⟩ := polyBounded_of_pbound hb
  exact ⟨c, fun ω m hm => (length_lt_size_enc m).le.trans ((size_enc_le_of_mem hm).trans ((le ω).trans (hc _)))⟩

/-- If a party can compute `z` from its data `x` and the messages `t`, then one algorithm computes `z` from its view. -/
theorem Readable.exists_algorithm {u : ∀ κ, A κ → I × Tape} (read : Readable u) {Ω Z : Type} [Coded Z] [Nonempty Z]
    (x : Ω → Σ κ, A κ) (t : Ω → List Message) (z : Ω → Z) (h : Yields (fun ω => ext enc A (x ω)) t z)
    (hZ : Recognized (enc : Unit → Tree) fun _ => Z := by ptime) :
    ∃ alg : ℕ → View I → Z, Efficient alg ∧ ∀ ω, alg (x ω).1 ⟨(u _ (x ω).2).1, (u _ (x ω).2).2, t ω⟩ = z ω :=
  Yields.exists_efficient (A := fun _ => View I) (hZ := hZ) fun _ _ ω hκ view =>
    h ω (hκ.node (read (fun y => x (ω y)) hκ ((View.ptime_input view).pair (View.ptime_tape view))))
      (View.ptime_messages view)

section
variable [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]

/-- The algorithms of the two parties, when each reads its data from its input and its tape. Every message is cut off at a
length that no honest message exceeds. -/
theorem Talks.exists_algorithms {τ : ∀ κ, A κ → B κ → T κ} (h : Talks enc R τ) (hA : Bounded enc A) (hB : Bounded enc B)
    {u : ∀ κ, A κ → I × Tape} {v : ∀ κ, B κ → J × Tape} (readA : Readable u) (readB : Readable v)
    {outA : ∀ κ, A κ × T κ → X} {outB : ∀ κ, B κ × T κ → Y} (hX : Efficient outA) (hY : Efficient outB)
    {n : ℕ → ℕ} (hn : PolyTime n) :
    ∃ (π : ℕ → ProtocolWithInputs I J X Y) (write : ∀ κ, T κ → List Message), IsPPT π ∧ Efficient write ∧
      ∀ κ, (π κ).coins = n κ ∧ (π κ).rounds = 2 * R κ ∧ ∀ x y,
        (π κ).history (u κ x).1 (v κ y).1 (u κ x).2 (v κ y).2 (π κ).rounds = write κ (τ κ x y) ∧
        (π κ).outA ⟨(u κ x).1, (u κ x).2, write κ (τ κ x y)⟩ = outA κ (x, τ κ x y) ∧
        (π κ).outB ⟨(v κ y).1, (v κ y).2, write κ (τ κ x y)⟩ = outB κ (y, τ κ x y) := by
  obtain ⟨f, g, alice, bob, same⟩ := h.messages
  let said (ω : Σ κ, A κ × B κ) := transcript (f ω) (g ω) (2 * R ω.1)
  have told : Equivalent (fun ω => enc ω.1) (fun ω => τ ω.1 ω.2.1 ω.2.2) said :=
    ⟨fun _ _ ω hκ hτ => ptime_transcript (same.forth ω hκ hτ),
      fun _ _ ω hκ ht => same.back ω hκ (ptime_of_transcript ht fun _ => by omega)⟩
  obtain ⟨c, short⟩ := exists_length_le (told.forth (fun ω => ω) ptree_ext h.ptime) (hA.prod hB)
  -- One algorithm for each thing that a party can compute.
  obtain ⟨write, hwrite, write_eq⟩ := told.forth.exists_efficient
  obtain ⟨sayA, hsayA, sayA_eq⟩ := readA.exists_algorithm (Ω := (Σ κ, A κ × B κ) × ℕ) (fun p => ⟨p.1.1, p.1.2.1⟩)
    (fun p => transcript (f p.1) (g p.1) p.2) (fun p => encode (f p.1 (p.2 / 2))) fun _ _ p knows ht =>
      have heard := ptime_of_transcript ht fun _ => rfl
      (alice (fun x => (p x).1) _ knows heard.fst heard.snd).encode
  obtain ⟨sayB, hsayB, sayB_eq⟩ := readB.exists_algorithm (Ω := (Σ κ, A κ × B κ) × ℕ) (fun p => ⟨p.1.1, p.1.2.2⟩)
    (fun p => transcript (f p.1) (g p.1) p.2) (fun p => encode (g p.1 (p.2 / 2))) fun _ _ p knows ht =>
      have heard := ptime_of_transcript ht fun _ => rfl
      (bob (fun x => (p x).1) _ knows heard.snd heard.fst).encode
  obtain ⟨endA, hendA, endA_eq⟩ := readA.exists_algorithm (Ω := Σ κ, A κ × B κ) (fun ω => ⟨ω.1, ω.2.1⟩) said
    (fun ω => outA ω.1 (ω.2.1, τ ω.1 ω.2.1 ω.2.2))
    (fun _ _ ω knows ht => hX.call knows.fst (knows.snd.node (told.back ω knows.fst ht))) (.of_listed (.const X))
  obtain ⟨endB, hendB, endB_eq⟩ := readB.exists_algorithm (Ω := Σ κ, A κ × B κ) (fun ω => ⟨ω.1, ω.2.2⟩) said
    (fun ω => outB ω.1 (ω.2.2, τ ω.1 ω.2.1 ω.2.2))
    (fun _ _ ω knows ht => hY.call knows.fst (knows.snd.node (told.back ω knows.fst ht))) (.of_listed (.const Y))
  let π (κ : ℕ) : ProtocolWithInputs I J X Y :=
    ⟨n κ, 2 * R κ, fun w => (sayA κ w).take (κ ^ c + c), fun w => (sayB κ w).take (κ ^ c + c), endA κ, endB κ⟩
  have ppt : IsPPT π := ⟨hn, ((PTime.const 2).mulNat h.rounds).polyTime, by dsimp only [π]; efficient [hsayA.call],
    by dsimp only [π]; efficient [hsayB.call], hendA, hendB, c, fun _ => by simp [π]⟩
  refine ⟨π, write, ppt, hwrite, fun κ => ⟨rfl, rfl, fun x y => ?_⟩⟩
  -- By induction, the protocol sends the messages of the conversation.
  rw [write_eq ⟨κ, x, y⟩]
  refine ⟨eq_ofFn_before rfl fun k lt ih => ?_, endA_eq ⟨κ, x, y⟩, endB_eq ⟨κ, x, y⟩⟩
  have uncut := List.take_of_length_le (short ⟨κ, x, y⟩ _ (List.mem_ofFn.2 ⟨⟨k, lt⟩, rfl⟩))
  rw [ProtocolWithInputs.history_succ, ih]
  refine congrArg (_ ++ [·]) (.trans ?_ uncut)
  simp only [before, inTurn]
  split
  · exact congrArg _ (sayA_eq (⟨κ, x, y⟩, k))
  · exact congrArg _ (sayB_eq (⟨κ, x, y⟩, k))

/-- **A conversation about inputs and private coins is a PPT protocol.** A party's view holds its input, its coins written as
a `tape`, and what was said. -/
theorem Talks.exists_protocol [∀ κ, Finite (C κ)] [∀ κ, Nonempty (C κ)] {τ : ∀ κ, A κ × C κ → B κ × C κ → T κ}
    (h : Talks enc R τ) (hA : Bounded enc A) (hB : Bounded enc B) (hC : IsTape enc C) {inA : ∀ κ, A κ → I}
    {inB : ∀ κ, B κ → J} (readA : Readable inA) (readB : Readable inB) {outA : ∀ κ, (A κ × C κ) × T κ → X}
    {outB : ∀ κ, (B κ × C κ) × T κ → Y} (hX : Efficient outA) (hY : Efficient outB) :
    ∃ (π : ℕ → ProtocolWithInputs I J X Y) (tape : ∀ κ, C κ → Tape) (write : ∀ κ, T κ → List Message),
      IsPPT π ∧ Efficient tape ∧ Efficient write ∧ ∀ κ, (π κ).rounds = 2 * R κ ∧
        (∀ x y, (π κ).views (inA κ x) (inB κ y) = ((unif (C κ)).prod (unif (C κ))).map fun r =>
          (⟨inA κ x, tape κ r.1, write κ (τ κ (x, r.1) (y, r.2))⟩, ⟨inB κ y, tape κ r.2, write κ (τ κ (x, r.1) (y, r.2))⟩)) ∧
        ∀ x y, (π κ).outA ⟨inA κ x.1, tape κ x.2, write κ (τ κ x y)⟩ = outA κ (x, τ κ x y) ∧
          (π κ).outB ⟨inB κ y.1, tape κ y.2, write κ (τ κ x y)⟩ = outB κ (y, τ κ x y) := by
  obtain ⟨n, tape, hn, htape, read, uniform⟩ := hC.exists_tape
  obtain ⟨π, write, ppt, hwrite, runs⟩ := h.exists_algorithms (hA.prod hC.bounded) (hB.prod hC.bounded) (readA.prod read)
    (readB.prod read) hX hY hn
  refine ⟨π, tape, write, ppt, htape, hwrite, fun κ => ?_⟩
  obtain ⟨coins, rounds, runs⟩ := runs κ
  refine ⟨rounds, fun x y => ?_, fun x y => (runs x y).2⟩
  rw [ProtocolWithInputs.views, coins, uniform, law, Law.map_prod_map, Law.map_map]
  exact congrArg (Law.map _) (funext fun r => by rw [← (runs (x, r.1) (y, r.2)).1])

end

/-! ## From a protocol to a conversation -/

variable {π : ℕ → ProtocolWithInputs I J X Y}

theorem ProtocolWithInputs.length_le_of_mem_history {π : ProtocolWithInputs I J X Y} {n : ℕ}
    (short : (∀ v, (π.sayA v).length ≤ n) ∧ ∀ v, (π.sayB v).length ≤ n) (x : I) (y : J) (r s : Tape) (k : ℕ) :
    ∀ m ∈ π.history x y r s k, m.length ≤ n := by
  induction k with
  | zero => simp [history]
  | succ k ih => grind [history]

/-- Whoever has both inputs and both tapes can run the protocol alone. -/
theorem IsPPT.ptime_history (h : IsPPT π) : PTime (ext enc fun _ : ℕ => (I × Tape) × J × Tape) fun ω =>
    (π ω.1).history ω.2.1.1 ω.2.2.1 ω.2.1.2 ω.2.2.2 (π ω.1).rounds := by
  obtain ⟨c, short⟩ := h.short
  obtain ⟨d, bit⟩ := Tree.exists_size_le (enc : Bool → Tree)
  have rounds := h.rounds.ptime
  refine PTime.recurrence_of_small
    (σ := fun (ω : Σ _ : ℕ, (I × Tape) × J × Tape) => (π ω.1).history ω.2.1.1 ω.2.2.1 ω.2.1.2 ω.2.2.2)
    (f := fun ω k t => t ++ [if k % 2 = 0 then (π ω.1).sayA ⟨ω.2.1.1, ω.2.1.2, t⟩ else (π ω.1).sayB ⟨ω.2.2.1, ω.2.2.2, t⟩])
    (b := fun ω => (π ω.1).rounds * ((ω.1 ^ c + c) * (d + 1) + 1 + 1) + 1) (fun _ _ _ => rfl) rounds.weaken .nil
    (by ptime [h.sayA.call, h.sayB.call]) (PTime.pbound (by ptime)) fun ω k le => ?_
  grw [size_enc_list_le (k := (ω.1 ^ c + c) * (d + 1) + 1) fun m hm => ?_, ProtocolWithInputs.length_history, le]
  grw [size_enc_list_le fun b _ => bit b, ProtocolWithInputs.length_le_of_mem_history (short ω.1) _ _ _ _ _ m hm]

/-- **A PPT protocol is a conversation about the inputs and the tapes.** -/
theorem IsPPT.talks (h : IsPPT π) : Talks enc (fun κ => (π κ).rounds) fun κ (x : I × Tape) (y : J × Tape) =>
    (π κ).history x.1 y.1 x.2 y.2 (π κ).rounds := by
  let Ω := Σ _ : ℕ, (I × Tape) × J × Tape
  let t (ω : Ω) := (π ω.1).history ω.2.1.1 ω.2.2.1 ω.2.1.2 ω.2.2.2
  let f (ω : Ω) (k : ℕ) : Message := if k % 2 = 0 then (π ω.1).sayA ⟨ω.2.1.1, ω.2.1.2, t ω k⟩ else []
  let g (ω : Ω) (k : ℕ) : Message := if k % 2 = 0 then [] else (π ω.1).sayB ⟨ω.2.2.1, ω.2.2.2, t ω k⟩
  have merged (ω : Ω) (k : ℕ) : t ω k = .ofFn (before (fun j => f ω j ++ g ω j) k) :=
    eq_ofFn_before rfl fun j _ _ => by simp only [t, f, g, ProtocolWithInputs.history_succ]; split <;> simp
  have merge {γ : Type} {c : γ → Tree} {ω : γ → Ω} {k : γ → ℕ} (hf : PTime c fun x => before (f (ω x)) (k x))
      (hg : PTime c fun x => before (g (ω x)) (k x)) : PTime c fun x => t (ω x) (k x) :=
    .congr (.ofFn (.of_listed_fin hf.listed) (hf.unlam.append hg.unlam)) fun _ => merged ..
  refine .of_messages (M := fun _ => Message) (N := fun _ => Message) f g h.rounds.ptime h.ptime_history
    (fun _ _ ω k knows own other => ?_) (fun _ _ ω k knows own other => ?_)
    ⟨fun _ _ ω _ ht => ?_, fun _ _ ω _ said => merge said.fst said.snd⟩
  · have hk := PTime.of_listed_fin own.listed
    exact .ite (by ptime) (h.sayA.call knows.fst (View.ptime_mk knows.snd.fst knows.snd.snd (merge own other))) .nil
  · have hk := PTime.of_listed_fin own.listed
    exact .ite (by ptime) .nil (h.sayB.call knows.fst (View.ptime_mk knows.snd.fst knows.snd.snd (merge other own)))
  · have all := ptime_of_ofFn (ht.congr fun _ => (merged ..).symm)
    refine .pair (.lam all.listed ?_) (.lam all.listed ?_)
    · exact (PTime.ite (c := fun p => p.2.val % 2 = 0) (by ptime) all.unlam .nil).congr fun p => by grind [before]
    · exact (PTime.ite (c := fun p => p.2.val % 2 = 0) (by ptime) .nil all.unlam).congr fun p => by grind [before]

end OTThreshold
