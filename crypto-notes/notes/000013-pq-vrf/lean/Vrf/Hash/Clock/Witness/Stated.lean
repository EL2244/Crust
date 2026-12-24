import Vrf.Hash.Clock.Main
import Vrf.Hash.Lottery.Proof.Fixed
/-! # Pins: the figures of Theorem 7 at the page's shapes, and the signed lottery of 514 B -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum Quantum.Textbook Vrf.Core
section
variable {I Q α : Type} {R : Q → Type} (o : Q → Bool) (forges : (I → Prog Q R α) → ℝ) (v : ℕ)
/-- 4q/2^128, where q includes the v hashes of the verifier. -/
def Four : Prop := ∀ A (q : ℕ), (∀ i, Law.Calls o (A i) q) → forges A ≤ 4 * (q + v) / 2 ^ 128
/-- 24q²/2^128, where q includes the classical queries too. -/
def TwentyFour : Prop := ∀ (A : Attacker I Q R α) (q d c : ℕ), A.Caps o 1 q d c → d ≤ q → forges A.shadow ≤ 24 * (q + c + v) ^ 2 / 2 ^ 128
end
/-- Owners that break a rule miss both figures. -/
def Misses : Prop := ∀ (X : Type) (e : Point (eights 13) (Unit × Bool) ↪ X),
  let T : Mount _ X Bool _ := .listed (pure ()) fun _ => ()
  ∀ S ∈ [late (oracle e) T, rolled (oracle e) T, shared (oracle e) T],
    ¬ Four Sum.isLeft (S.forges (rom X)) 3078 ∧ ¬ TwentyFour Sum.isLeft (S.forges (rom X)) 3078
/-- Both figures for one owner, with the roots in the key and under a tree, with the verifier's hashes at each shape of the page. -/
def Alone : Prop := ∀ z ∈ [(eights 13, 3078), (eights 4, 3069), (eights 3, 3068),
    (singles 20, 2062), (singles 10, 2052), (singles 0, 2042)],
  ∀ (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point z.1 (Pk × Msg) ↪ X),
  (∀ (other : Calls X Aux) pk, Off e other → let P := (clocked (oracle e) (.listed other pk)).forges (rom X)
    Four Sum.isLeft P z.2 ∧ TwentyFour Sum.isLeft P z.2) ∧
  ∀ (t : Top ↪ X) other pk, Disjoint (Set.range e) (Set.range t) → Off e other → Off t other →
    let P := (clocked (oracle e) (.hung (Aux := Aux) t other pk)).forges (rom X)
    Four Sum.isLeft P z.2 ∧ TwentyFour Sum.isLeft P z.2
/-- The terms of proofs.md at eight keys for each 1,024 slots, for one owner and for n ≤ 2^20. -/
def Terms : Prop := ∀ (n : ℕ) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (other : Calls X Aux) pk,
  let fine {I Q α : Type} {R : Q → Type} (o : Q → Bool) (P : (I → Prog Q R α) → ℝ) (ε : ℝ) :=
    (∀ A (q : ℕ), (∀ i, Law.Calls o (A i) q) → P A ≤ (3 * q + 3080) / 2 ^ 128 + ε) ∧
    ∀ (A : Attacker I Q R α) (q d c : ℕ), A.Caps o 1 q d c →
      P A.shadow ≤ ((√(3078 + c) + 2 * √(d * q)) ^ 2 + (2 * √(1 + c) + 4 * √(d * q)) ^ 2) / 2 ^ 128 + ε
  (∀ e : Point (eights 13) (Pk × Msg) ↪ X, Off e other →
    fine Sum.isLeft ((clocked (oracle e) (.listed other pk)).forges (rom X)) (1 / 2 ^ 229)) ∧
  ∀ e : Fin n → Point (eights 13) (Pk × Msg) ↪ X, 0 < n → n ≤ 2 ^ 20 → Salted e → (∀ u, Off (e u) other) →
    fine Sum.isLeft (Crowd.forges (fun u => clocked (oracle (e u)) (.listed other pk)) (rom X)) (1 / 2 ^ 189)
/-- **The signed lottery.** The key is the lottery's, the salt and the root, 64 bytes, and the thief holds each lottery's seed.
The lottery hashes the inputs of the Rust crate and the signature those of ref.py. A ticket and a signature take 514 bytes. -/
def Signed : Prop := let T := Lottery.oneBeacon; let s := eights 13
  (∀ (n L : ℕ) (ρ : Fin n → Half), 0 < n → n ≤ 2 ^ 36 → Function.Injective ρ → L + 4 < 2 ^ 64 →
    ∃ (e : Fin n → Point s ((Str 32 × Str 16) × Short L) ↪ Bytes) (f : Hash.Point Node Node Lottery.Draw ↪ Bytes),
      (∀ u p, e u p = (p.keyed (ρ u)).bytes (ρ u)) ∧ ⇑f = Lottery.bytes ∧
      let P := Crowd.forges (fun u => clocked (oracle (e u))
        (.listed (ChainTree.scheme f T.shape).keygen fun k => (k.1.1, k.2 ⟨0, by decide⟩))) (rom Bytes)
      Four Sum.isLeft P 3078 ∧ TwentyFour Sum.isLeft P 3078) ∧
  ∀ (π : ChainTree.Proof) (σ : Sig s), π.2.length = T.h → σ.path.length = s.g →
    (List.ofFn π.1 ++ (π.2.map List.ofFn).flatten ++ σ.bytes).length = 514
/-- Random salts repeat with chance at most n²/2^129, which is 2^-57 for 2^36 owners. -/
def Salts : Prop := ∀ n : ℕ, let p := pr (unif (Fin n → Node)) fun v => ¬ Function.Injective fun u => cut 16 (v u)
  p ≤ n ^ 2 / 2 ^ 129 ∧ (n ≤ 2 ^ 36 → p ≤ 1 / 2 ^ 57)
/-- The VRFs above signing keys at 2^20 slots: 2^10 chains of 2^10 slots with up to 2^20 owners, and a table with up to 2^40. -/
def Upper : Prop := ∀ (X Msg : Type) [Fintype Msg] (n : ℕ) (sub : Fin n → ℕ → Half) corrupt,
  (∀ e : Joined.Spot Msg ↪ X, let s : ChainTree.Shape := ⟨10, 1024, by decide, by decide⟩
    (n ≤ 2 ^ 20 → Secrecy.Secret (Joined.layout e s sub corrupt).sim (1 / 2 ^ 216) ((n * (2 ^ 10 * 1027 + 1)) ^ 2 / 2 ^ 257)) ∧
    (∀ E A, Tabled E All → (Joined.scheme e s 0).forks E A ≤ collision E (oracle e) ((Joined.finder e s).run A ())) ∧
    Adds (Joined.finder e s) All All 2070 ∧ Rare ((Joined.scheme e s 0).forks (rom X)) All 2072 ∧
    Bias.Bounds (Joined.scheme e s 0).toVerifier 1036 (3 / 2 ^ 256)) ∧
  ∀ e : JoinedTable.Spot Msg ↪ X,
    (n ≤ 2 ^ 40 → Secrecy.Secret (JoinedTable.layout e 20 sub corrupt).sim (1 / 2 ^ 128)
      ((n * (4 * 2 ^ 20 + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129)) ∧
    (∀ E A, Tabled E All → (JoinedTable.scheme e 20 0).forks E A ≤ collision E (oracle e) ((JoinedTable.finder e 20).run A ())) ∧
    Adds (JoinedTable.finder e 20) All All 44 ∧ Rare ((JoinedTable.scheme e 20 0).forks (rom X)) All 46 ∧
    Bias.Bounds (JoinedTable.scheme e 20 0).toVerifier 23 (3 / 2 ^ 256)
/-- The verifier's 3,078 hashes, the figure 20 beside ε, and the pairs that two proofs with different outputs name. -/
def Counts : Prop := ∀ (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point (eights 13) (Pk × Msg) ↪ X),
  (∀ t m σ, (root (oracle e) t m σ).Calls (fun _ => true) 3078) ∧
  (∀ (other : Calls X Aux) pk, Off e other → let S := clocked (oracle e) (.listed other pk)
    ∀ (A : Attacker _ _ (Two _ S.Reply) _) (q d c : ℕ), A.Caps Sum.isLeft 1 q d c → d ≤ q →
      S.forges (rom X) A.shadow ≤ 20 * (q + c + 3078) ^ 2 / 2 ^ 128 + 1 / 2 ^ 229) ∧
  (∀ (g : Joined.Spot Msg → Node) s pk p m π π' y y', Joined.verify (M := Id) g s pk p m π = some y →
    Joined.verify (M := Id) g s pk p m π' = some y' → y = y' ∨
      ∃ w ∈ lastDiff (Joined.root (noted g) s p π).2 (Joined.root (noted g) s p π').2, w.1 ≠ w.2 ∧ g w.1 = g w.2) ∧
  ∀ (g : JoinedTable.Spot Msg → Node) h pk c m π π' y y', JoinedTable.verify (M := Id) g h pk c m π = some y →
    JoinedTable.verify (M := Id) g h pk c m π' = some y' → y = y' ∨
      ∃ w ∈ lastDiff (JoinedTable.root (noted g) h pk c π).2 (JoinedTable.root (noted g) h pk c π').2, w.1 ≠ w.2 ∧ g w.1 = g w.2

theorem misses_of {X Msg : Type} {S : Evolving X (fun _ => Node) Msg} (h : Loses S) :
    ¬ Four Sum.isLeft (S.forges (rom X)) 3078 ∧ ¬ TwentyFour Sum.isLeft (S.forges (rom X)) 3078 := by
  obtain ⟨A, c, a⟩ := h
  refine ⟨fun k => absurd (a.trans (k A _ c)) (by norm_num), fun k => ?_⟩
  obtain ⟨B, b, m⟩ := (Delay.playsAll _ _ _ _ _).1 A _ c
  have : S.forges (rom X) A = S.forges (rom X) B.shadow :=
    (Prog.Same.right _ fun z => Prog.Same.left (Prog.Same.serve (m _) _ _) _).pr _
  exact absurd ((a.trans_eq this).trans (k B 0 0 _ b le_rfl)) (by norm_num)
theorem misses : Misses := fun X e => by
  obtain ⟨a, b, c⟩ := witnesses.1 X e
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨misses_of a, misses_of b, misses_of c⟩
theorem alone : Alone := fun z hz X Msg Pk Aux _ _ e => by
  have v : z.1.checks = z.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [← v]
  refine ⟨fun other pk h => ⟨fun A q c => (forward.2.1 _ X Msg Pk Aux e other pk h A q c).2,
    fun A q d c k l => ((forward.2.2.1 _ X Msg Pk Aux e other pk h A q d c k).2 l).2⟩, fun t other pk a b c => ?_⟩
  exact under_tree.2 _ X Msg Pk Aux e t other pk a b c
theorem terms : Terms := fun n X Msg Pk Aux _ _ other pk => by
  have v : ((eights 13).checks : ℝ) = 3078 := by rw [figures.1.2.1]; rfl
  refine ⟨fun e h => ⟨fun A q c => ?_, fun A q d c k => ?_⟩, fun e n0 hn a h => ?_⟩
  · have := (forward.2.1 _ X Msg Pk Aux e other pk h A q c).1
    rw [v] at this; linarith [(figures.1.1 13).2.2]
  · have := (forward.2.2.1 _ X Msg Pk Aux e other pk h A q d c k).1
    rw [v] at this; linarith [(figures.1.1 13).2.2]
  · have m : (n : ℝ) ^ 2 * (eights 13).clash ≤ 1 / 2 ^ 189 := by
      have : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
      have : 0 ≤ (eights 13).clash := by unfold Shape.clash; positivity
      exact le_trans (by gcongr) (many.2.2.2.2.1 13).le
    refine ⟨fun A q c => ?_, fun A q d c k => ?_⟩
    · have := (many.2.1 _ n X Msg Pk Aux e other pk n0 (by omega) a h A q c).1
      rw [v] at this; linarith
    · have := (many.2.2.1 _ n X Msg Pk Aux e other pk n0 (by omega) a h A q d c k).1
      rw [v] at this; linarith
theorem signed : Signed := by
  refine ⟨fun n L ρ n0 hn i l => ?_, fun π σ a b => ?_⟩
  · obtain ⟨e, h, k, -⟩ := many_witnesses.2.1 (eights 13) n 32 16 L ρ l
    let f : Hash.Point Node Node Lottery.Draw ↪ Bytes := ⟨_, Lottery.encoded⟩
    have : Finite (Short L) := (List.finite_length_le _ L).to_subtype
    have o : ∀ u p, f p ∉ Set.range (e u) := by
      rintro u p ⟨x, c⟩
      have z : (f p).head? = some 0 := by cases p <;> rfl
      rw [← c, h] at z
      rcases x with _|_|_|_|_|_|_|_|_ <;> cases z
    have off : ∀ u, Off (e u) (ChainTree.scheme f Lottery.oneBeacon.shape).keygen := fun u =>
      .sample_bind fun x => (Sim.off (e u)).bind (ChainTree.sim_key (Sim.off (e u)) (H := oracle f) (H' := oracle f)
        (fun p => off_call (o u p)) Lottery.oneBeacon.shape x) fun k => (Sim.off (e u)).pure (k, x)
    exact ⟨e, f, h, rfl, fun A q c => (many.2.1 _ n _ _ _ _ e _ _ n0 (by omega) (k.2 i) off A q c).2 hn,
      fun A q d c b l => (many.2.2.1 _ n _ _ _ _ e _ _ n0 (by omega) (k.2 i) off A q d c b).2 l hn⟩
  · rw [List.eq_nil_of_length_eq_zero a, List.length_append, figures.2.1.1 _ σ b]; simp [eights, Chains.size, Chains.bytes]
theorem salts : Salts := fun n => by
  have k : pr (unif (Fin n → Node)) (fun v => ¬ Function.Injective fun u => cut 16 (v u)) ≤ n ^ 2 / 2 ^ 129 := by
    have := Delay.pr_birthday Delay.spread_half (fun u : Fin n => u) fun _ _ a => a
    rw [Fintype.card_fin] at this
    exact le_trans (by convert this using 3) (by linarith : (n : ℝ) ^ 2 / 2 * (1 / 2 ^ 128) ≤ _)
  refine And.intro k fun h => k.trans ?_
  have : (n : ℝ) ≤ 2 ^ 36 := by exact_mod_cast h
  exact le_trans (b := (2 ^ 36) ^ 2 / 2 ^ 129) (by gcongr) (by norm_num)
theorem upper' : Upper := fun X Msg _ n sub b => by
  refine ⟨fun e => ⟨fun h => ?_, (above.2.2.1 X Msg e _).1, (above.2.2.1 X Msg e _).2.1, (above.2.2.1 X Msg e _).2.2,
      above.2.2.2.1 X Msg e _⟩,
    fun e => ⟨fun h => above_table.1 X Msg e 20 n sub b (by decide) (by omega), (above_table.2.2.1 X Msg e _).1,
      (above_table.2.2.1 X Msg e _).2.1, (above_table.2.2.1 X Msg e _).2.2, above_table.2.2.2.1 X Msg e _ (by decide)⟩⟩
  have : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h
  have := above.1 X Msg e ⟨10, 1024, by decide, by decide⟩ n sub b (1 / 2 ^ 216) (by push_cast; linarith)
  convert this using 4
  norm_num
theorem counts : Counts := fun X Msg Pk Aux _ _ e => by
  refine ⟨honest.2.2.1 _ X _ e, fun other pk h A q d c k l => ?_,
    fun g s pk p m π π' y y' a b => or_iff_not_imp_left.2 (above.2.1 Msg g s pk p m π π' y y' a b),
    fun g s pk p m π π' y y' a b => or_iff_not_imp_left.2 (above_table.2.1 Msg g s pk p m π π' y y' a b)⟩
  have := ((forward.2.2.1 _ X Msg Pk Aux e other pk h A q d c k).2 l).1
  rw [show ((eights 13).checks : ℝ) = 3078 by rw [figures.1.2.1]; rfl] at this
  linarith [(figures.1.1 13).2.2]
theorem stated : Misses ∧ Alone ∧ Terms ∧ Signed ∧ Salts ∧ Upper ∧ Counts := ⟨misses, alone, terms, signed, salts, upper', counts⟩
end Vrf.Hash.Clock
