import Vrf.Hash.Clock.Proof.Fair
import Vrf.Hash.Clock.Proof.Hung
import Vrf.Hash.Clock.Witness.Pins
import Vrf.Hash.Secrecy.Witness.Pins
/-! # The VRFs above the signing keys: pins, controls, and the link to `Mount.hung` -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum Vrf.Core Vrf.Hash.Secrecy
variable {X Msg : Type}

/-- The maker of the values in the leaves of a chain tree. It returns the seed with them. -/
def Joined.heads (e : Joined.Spot Msg ↪ X) (s : ChainTree.Shape) : Calls X (Node × (ℕ → Node)) := do
  let x ← sample (unif Node); let v ← each _ fun c : Fin (2 ^ s.h) => ChainTree.secret (oracle e ∘ .inl) s x c 0
  pure (x, fun c => v (.ofNat _ c))
/-- The same for a Merkle table, with the seed and the salt. -/
def JoinedTable.heads (e : JoinedTable.Spot Msg ↪ X) (h : ℕ) : Calls X ((Node × Half) × (ℕ → Node)) := do
  let x ← sample (unif Node); let t := cut 16 (← oracle e (.inl (.salt x)))
  let v ← each _ fun c : Fin (2 ^ h) => Hash.Table.leaf (oracle e ∘ .inl) x t c
  pure ((x, t), fun c => v (.ofNat _ c))
/-- With these makers, `Mount.hung` publishes the keys of `Joined` and `JoinedTable`. -/
def Links : Prop := ∀ (s : Shape) (X Msg Pk : Type) (pk : Node → Pk) (g : X → Node) (r : s.Roots),
  (∀ (e : Joined.Spot Msg ↪ X) (s' : ChainTree.Shape), s'.h = s.h - s.g →
    fixed g ((fun p => (p.2, p.1.1)) <$> (Mount.hung (Msg := Msg) (.trans .inr e) (Joined.heads e s') pk).publish r) =
    fixed g ((fun k => (k.1, k.2.1)) <$> (Joined.scheme e s' fun c => r (.ofNat _ c)).keygen)) ∧
  ∀ e : JoinedTable.Spot Msg ↪ X,
    fixed g ((fun p => (Fin.append p.1.1.2 p.2, p.1.1.1)) <$>
      (Mount.hung (Msg := Msg) (.trans .inr e) (JoinedTable.heads e (s.h - s.g)) pk).publish r) =
    fixed g ((fun k => (k.1, k.2.1)) <$> (JoinedTable.scheme e (s.h - s.g) fun c => r (.ofNat _ c)).keygen)
/-- The premises of `Hung` hold for these makers, at the inputs of the Rust crate below the joins and those of ref.py elsewhere. -/
def Mounts : Prop := ∀ (s : Shape) (n L : ℕ) (ρ : Half) (e : Point s (Str n × Short L) ↪ Bytes), (∀ p, e p = p.forget.bytes ρ) →
  (∃ f : Joined.Spot Bytes ↪ Bytes, ⇑f = Sum.elim Hash.Point.bytes Top.bytes ∧ Disjoint (Set.range e) (Set.range f) ∧
    ∀ s', Off e (Joined.heads f s') ∧ Off (.trans .inr f) (Joined.heads f s')) ∧
  ∃ f : JoinedTable.Spot Bytes ↪ Bytes, ⇑f = Sum.elim Hash.Point.bytes Top.bytes ∧ Disjoint (Set.range e) (Set.range f) ∧
    ∀ h, Off e (JoinedTable.heads f h) ∧ Off (.trans .inr f) (JoinedTable.heads f h)
/-- What a proof and a corruption open, what a corruption returns, and whose roots an owner holds. -/
def Opening : Prop := ∀ (X Msg : Type) (n : ℕ) (sub : Fin n → ℕ → Half) (b : Bool) (u : Fin n),
  (∀ (e : Joined.Spot Msg ↪ X) s, let S := Joined.system e s sub b
    (∀ x y, S.opens [(.prove u x (), true)] y ↔ y.1 = u ∧ y.2.1.1 = x.1.1 ∧ y.2.1.2 ≤ x.1.2) ∧
    (∀ y, S.opens [(.corrupt u, true)] y ↔ y.1 = u) ∧
    (∀ pk k, S.act pk (.corrupt u) k = pure (if b then some (k u).2 else none, k)) ∧ Leaves (fun k => (k.2 u).2.2 = sub u) S.start) ∧
  ∀ (e : JoinedTable.Spot Msg ↪ X) h, let S := JoinedTable.system e h sub b
    (∀ x y, S.opens [(.prove u x (), true)] y ↔ y.1 = u ∧ y.2.1 = x.1) ∧ (∀ y, S.opens [(.corrupt u, true)] y ↔ y.1 = u) ∧
    (∀ pk k, S.act pk (.corrupt u) k = pure (if b then some (k u).2 else none, k)) ∧ Leaves (fun k => (k.2 u).2.2 = sub u) S.start
/-- Each owner's answer to a request for a proof is accepted, with the output of the game. -/
def Proves : Prop := ∀ (X Msg : Type) (n : ℕ) (sub : Fin n → ℕ → Half) (b : Bool) (u : Fin n),
  let run {P : Type} (S : System X fun _ => Node) (a : S.Act) (y : S.Entry) (π : S.Ans a → Option P)
      (check : S.Pub → P → Calls X (Option S.Out)) := S.chance (rom X) (fun r z => do
    let v ← (π r).elim (pure none) (check z.1); let w ← S.output z.1 y z.2.1; pure (v ≠ none ∧ v = w))
    fun _ => .ask (.inr (.act a)) .ret
  (∀ (e : Joined.Spot Msg ↪ X) s x, run (Joined.system e s sub b) (.prove u x ()) (u, x) (·.1)
    (fun k => (Joined.scheme e s 0).verify (k u) x) = 1) ∧
  ∀ (e : JoinedTable.Spot Msg ↪ X) h x, run (JoinedTable.system e h sub b) (.prove u x ()) (u, x) (·.1)
    (fun k => (JoinedTable.scheme e h 0).verify (k u) x) = 1
/-- If a proof is counted as opening its own input alone, the output on another message is predicted with one call. -/
def Tells : Prop := ∀ (X : Type) (sub : Fin 1 → ℕ → Half),
  (∀ e : Joined.Spot Bool ↪ X, Witness.Loses { Joined.system e Witness.line sub false with
    opens := fun l y => (.prove y.1 y.2 (), true) ∈ l } 1) ∧
  ∀ e : JoinedTable.Spot Bool ↪ X, Witness.Loses { JoinedTable.system e 0 sub false with
    opens := fun l y => (.prove y.1 y.2 (), true) ∈ l } 1
/-- Systems whose outputs omit the secret lose to one call. -/
def Bare : Prop := ∀ (X : Type) (sub : Fin 1 → ℕ → Half),
  (∀ e : Joined.Spot Bool ↪ X, Witness.Loses { Joined.system e Witness.line sub false with
    output := fun pk y _ => some <$> ChainTree.output (oracle e ∘ .inl) Witness.line (pk y.1) y.2.1 0 y.2.2 } 1) ∧
  ∀ e : JoinedTable.Spot Bool ↪ X, Witness.Loses { JoinedTable.system e 1 sub false with
    output := fun pk y _ => some <$> Hash.Table.output (oracle e ∘ .inl) 1 (pk y.1) y.2.1 0 y.2.2 } 1

theorem nodeI_congr {N : Type} {par : ℕ → ℕ → N → N → N} {f f' : ℕ → N} (l i : ℕ) (h : ∀ c < (i + 1) * 2 ^ l, f c = f' c) :
    nodeI par f l i = nodeI par f' l i := by
  induction l generalizing i with
  | zero => exact h i (by simp)
  | succ l ih =>
    have := Nat.two_pow_pos l
    rw [nodeI_succ, nodeI_succ, ih _ fun c a => h c (by rw [pow_succ]; nlinarith), ih _ fun c a => h c (by rw [pow_succ]; nlinarith)]
theorem links : Links := fun s X Msg Pk pk g r => by
  let S := Sim.fixed (V := fun _ : X => Node) g
  refine ⟨fun e s' l => ?_, fun e => ?_⟩
  · have o := sim_oracle e g
    simp only [Joined.heads, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, Functor.map_map, map_pure]
    rw [fixed_bind, fixed_bind]; congr 1; funext x
    rw [fixed_bind, sim_each S fun _ => ChainTree.sim_secret S (H := oracle e ∘ .inl) (H' := (g ∘ e) ∘ .inl) (fun _ => o _) ..,
        PMF.pure_bind, each_id,
      Hop.fixed_map, S.node (fun _ _ _ _ => sim_oracle _ g _) fun _ =>
          sim_oracle _ g _, PMF.pure_map, fixed_bind, Joined.sim_key S o, PMF.pure_bind]
    refine congrArg (fun y => PMF.pure (y, x)) (Eq.trans ?_ (congrArg (nodeI _ _ · 0) l.symm))
    exact nodeI_congr _ _ fun c a => by rw [ofNat_val (by simpa [l] using a)]; rfl
  · have o := sim_oracle e g
    simp only [JoinedTable.heads, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, Functor.map_map, map_pure]
    rw [fixed_bind, fixed_bind]; congr 1; funext x
    rw [fixed_bind, o, PMF.pure_bind, fixed_bind, sim_each S fun _ => Hash.Table.sim_leaf S
        (H := oracle e ∘ .inl) (H' := (g ∘ e) ∘ .inl) (fun _ => o _) ..,
      PMF.pure_bind, each_id, Hop.fixed_map, S.node (fun _ _ _ _ => sim_oracle _ g _) fun _ => sim_oracle _ g _, PMF.pure_map, fixed_bind,
      JoinedTable.sim_key S o, PMF.pure_bind]
    exact congrArg (fun y => PMF.pure (Fin.append _ y, x)) (nodeI_congr _ _ fun c a => by rw [ofNat_val (by simpa using a)]; rfl)
theorem spots (a b : ℕ) {s : Shape} {n L : ℕ} {ρ : Half} (e : Point s (Str n × Short L) ↪ Bytes) (h : ∀ p, e p = p.forget.bytes ρ) :
    ∃ f : Hash.Point (Str a) (Str b) Bytes ⊕ Top ↪ Bytes, ⇑f = Sum.elim Hash.Point.bytes Top.bytes ∧
      Disjoint (Set.range e) (Set.range f) ∧ ∀ p, f (.inl p) ∉ Set.range (Function.Embedding.inr.trans f) := by
  have z : ∀ p : Hash.Point (Str a) (Str b) Bytes, p.bytes.head? = some 0 := by rintro (_|_|_|_|_|_) <;> rfl
  have i : Function.Injective (Sum.elim (Hash.Point.bytes (a := a) (b := b)) Top.bytes) := by
    refine Function.Injective.sumElim (fun x y => (separated a b x y).1) (encodes s n ρ).2.1 ?_
    rintro p (_|_) k <;> cases (z p).symm.trans (congrArg List.head? k)
  refine ⟨⟨_, i⟩, rfl, Set.disjoint_left.2 ?_, fun p ⟨x, k⟩ => nomatch i (a₁ := .inr x) (a₂ := .inl p) k⟩
  rintro _ ⟨p, rfl⟩ ⟨x | x, k⟩ <;> rw [h] at k
  · rcases p with _|_|_|_|_|_|_|_|_ <;> cases (z x).symm.trans (congrArg List.head? k)
  · exact (encodes s n ρ).2.2 _ x k.symm
theorem mounts : Mounts := fun s n L ρ e h => by
  constructor
  · obtain ⟨f, a, b, c⟩ := spots 32 32 e h
    have k : ∀ {P : Type} (t : P ↪ Bytes), (∀ p, f (.inl p) ∉ Set.range t) → ∀ s', Off t (Joined.heads f s') := fun t o s' =>
      .sample_bind fun x => (Sim.off t).bind (sim_each (Sim.off t) fun _ => ChainTree.sim_secret (Sim.off t) (fun _ => off_call (o _)) ..)
        fun _ => (Sim.off t).pure _
    exact ⟨f, a, b, fun s' => ⟨k e (fun p => Set.disjoint_right.1 b ⟨_, rfl⟩) s', k _ c s'⟩⟩
  · obtain ⟨f, a, b, c⟩ := spots 48 16 e h
    have k : ∀ {P : Type} (t : P ↪ Bytes), (∀ p, f (.inl p) ∉ Set.range t) → ∀ s', Off t (JoinedTable.heads f s') := fun t o s' =>
      .sample_bind fun x => (Sim.off t).bind (off_call (o _)) fun _ => (Sim.off t).bind
        (sim_each (Sim.off t) fun _ => Hash.Table.sim_leaf (Sim.off t) (fun _ => off_call (o _)) ..) fun _ => (Sim.off t).pure _
    exact ⟨f, a, b, fun s' => ⟨k e (fun p => Set.disjoint_right.1 b ⟨_, rfl⟩) s', k _ c s'⟩⟩
theorem leaves_each {Q α : Type} {R : Q → Type} {n : ℕ} {p : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Leaves (P i) (p i)) :
    Leaves (fun v => ∀ i, P i (v i)) (each n p) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact leaves_bind (h 0) fun a b => leaves_bind (ih fun i => h i.succ) fun v c => Fin.cases b c
theorem opening : Opening := fun X Msg n sub b u => by
  refine ⟨fun e s => ⟨fun x y => ?_, fun y => ?_, fun _ _ => rfl, ?_⟩, fun e h => ⟨fun x y => ?_, fun y => ?_, fun _ _ => rfl, ?_⟩⟩
  any_goals exact leaves_bind (leaves_each (P := fun u (k : _ × Node × (ℕ → Half)) => k.2.2 = sub u) fun _ =>
    leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => by rfl) fun _ k => by exact k u
  all_goals simp [List.suffix_cons_iff]
  all_goals aesop
theorem Joined.start {n} (e : Joined.Spot Msg ↪ X) (s) (sub : Fin n → ℕ → Half) (b g) :
    ∃ p : PMF (Fin n → Node), fixed g (Joined.system e s sub b).start = p.map fun x =>
      (fun u => Joined.key (M := Id) (g ∘ e) s (sub u) (x u), fun u => ((x u, sub u), x u, sub u)) :=
  ⟨_, (Hop.fixed_map ..).trans ((congrArg _ (Joined.fixed_owners g (f := fun u x => (Joined.key (M := Id) (g ∘ e) _ (sub u) x, x, sub u))
    (fun u x => by rw [fixed_bind, Joined.sim_key (Sim.fixed g) (sim_oracle e g), PMF.pure_bind]; rfl) id fun _ _ =>
        id)).trans (PMF.map_comp ..))⟩
theorem JoinedTable.start {n} (e : JoinedTable.Spot Msg ↪ X) (h) (sub : Fin n → ℕ → Half) (b g) :
    ∃ p : PMF (Fin n → Node), fixed g (JoinedTable.system e h sub b).start = p.map fun x =>
      (fun u => JoinedTable.key (M := Id) (g ∘ e) h (sub u) (x u), fun u => ((x u, sub u), x u, sub u)) :=
  ⟨_, (Hop.fixed_map ..).trans
      ((congrArg _ (Joined.fixed_owners g (f := fun u x => (JoinedTable.key (M := Id) (g ∘ e) _ (sub u) x, x, sub u))
    (fun u x => by rw [fixed_bind, JoinedTable.sim_key (Sim.fixed g) (sim_oracle e g), PMF.pure_bind]; rfl) id fun _ _ => id)).trans
    (PMF.map_comp ..))⟩
/-- A run that wins from all seeds under each hash wins. -/
theorem sure {S : System X fun _ => Node} {n α} {win : S.Goal α} {A : S.Player α} {f : (X → Node) → (Fin n → Node) → S.Pub × S.σ}
    (s : ∀ g, ∃ p : PMF _, fixed g S.start = p.map (f g)) (h : ∀ g x,
      fixed g ((A (f g x).1).serve S.host ((f g x).1, (f g x).2, []) >>= fun r => win r.1 r.2) = .pure True) :
    S.chance (rom X) win A = 1 := by
  rw [System.chance, Env.Pr, rom, Env.law_random, Delay.lazy_of_fixed _ (p' := pure True) fun g => ?_]
  · simp [lazy_pure]
  obtain ⟨p, s⟩ := s g
  refine (fixed_bind ..).trans ?_
  rw [show fixed g ((S.game win).first ()) = _ from Hop.fixed_map g (fun y : S.Pub × S.σ => (y.1, y.1, y.2, [])) S.start, s,
    PMF.map_comp]
  exact (PMF.bind_map ..).trans ((congrArg _ (funext (h g))).trans (PMF.bind_const ..))
theorem seq {α β} {g : X → Node} {p : Calls X α} {a : α} (h : fixed g p = .pure a) (f : α → Calls X β) :
    fixed g (p >>= f) = fixed g (f a) := by rw [fixed_bind, h, PMF.pure_bind]
theorem proves : Proves := fun X Msg n sub b u => by
  refine ⟨fun e s x => sure (Joined.start e s sub b) fun g z => ?_, fun e h x => sure (JoinedTable.start e h sub b) fun g z => ?_⟩
  all_goals let S := Sim.fixed (V := fun _ : X => Node) g; have o := sim_oracle e g
  · refine (Witness.step (S := Joined.system e s sub b) (a := .prove u x ()) (g := g) (by
      exact S.map _ (S.map _ (Joined.sim_prove S o ..))) ..).trans
          ((seq (by rfl) _).trans ((seq (by exact Joined.sim_verify S o ..) _).trans
      ((seq (by exact S.map _ (ChainTree.sim_eval S (H' := (g ∘ e) ∘ .inl) (fun _ => o _) ..)) _).trans ?_)))
    have := Joined.opens.1 _ (g ∘ e) s (sub u) (z u) x.1 x.2
    exact congrArg PMF.pure (eq_true ⟨fun q => (nomatch this.symm.trans q), by simp only [Function.update_self]; exact this⟩)
  · refine (Witness.step (S := JoinedTable.system e h sub b) (a := .prove u x ()) (g := g) (by
      exact S.map _ (S.map _ (JoinedTable.sim_prove S o ..))) ..).trans
          ((seq (by rfl) _).trans ((seq (by exact JoinedTable.sim_verify S o ..) _).trans
      ((seq (by exact S.map _ (Hash.Table.sim_eval S (H' := (g ∘ e) ∘ .inl) (fun _ => o _) ..)) _).trans ?_)))
    have := JoinedTable.opens _ (g ∘ e) h (sub u) (z u) x.1 x.2
    exact congrArg PMF.pure (eq_true ⟨fun q => (nomatch this.symm.trans q), by simp only [Function.update_self]; exact this⟩)
theorem tells : Tells := fun X sub => ⟨fun e => Witness.loses_of Witness.card_node
    (fun k => .ask (.inr (.act (.prove 0 (Witness.pos 0, true) ()))) fun π =>
      .ask (.inl (e (.inl (.output (k 0) (ix 0) (ix 1) (π.1.elim 0 (·.1)) false)))) fun y => .ret [((0, Witness.pos 0, false), y)])
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => by
      obtain ⟨_, s⟩ := Joined.start e Witness.line sub false g
      exact Witness.from_seed (by exact s) fun x =>
          Witness.win ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩,
  fun e => Witness.loses_of Witness.card_node
    (fun k => .ask (.inr (.act (.prove 0 (0, true) ()))) fun π =>
      .ask (.inl (e (.inl (.output (k 0) (ix 0) (ix 1) (π.1.elim 0 (·.1)) false)))) fun y => .ret [((0, 0, false), y)])
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => by
      obtain ⟨_, s⟩ := JoinedTable.start e 0 sub false g
      exact Witness.from_seed (by exact s) fun x =>
          Witness.win ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩⟩
theorem bare : Bare := fun X sub => ⟨fun e => Witness.loses_of Witness.card_node
    (fun k => .ask (.inl (e (.inl (.output (k 0) (ix 0) (ix 1) 0 true)))) fun y => .ret [((0, Witness.pos 0, true), y)])
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g => by
      obtain ⟨_, s⟩ := Joined.start e Witness.line sub false g
      exact Witness.from_seed (by exact s) fun x => Witness.win ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩,
  fun e => Witness.loses_of Witness.card_node
    (fun k => .ask (.inl (e (.inl (.output (k 0) (ix 0) (ix 1) 0 true)))) fun y => .ret [((0, 0, true), y)])
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g => by
      obtain ⟨_, s⟩ := JoinedTable.start e 1 sub false g
      exact Witness.from_seed (by exact s) fun x => Witness.win ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩⟩
end Vrf.Hash.Clock
