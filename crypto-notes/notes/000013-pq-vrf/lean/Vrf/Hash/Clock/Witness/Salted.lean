import Vrf.Hash.Clock.Witness.Stated
/-! # Keys of 48 bytes: both sides at one salt -/
noncomputable section
namespace Vrf.Hash.Clock.OneSalt
open Classical Common Quantum Vrf.Core Vrf.Hash.Secrecy
variable {X Msg : Type}

/-- The maker of the table's leaves under a given salt. It returns the seed with them. -/
def heads (e : JoinedTable.Spot Msg ↪ X) (h : ℕ) (ρ : Half) : Calls X (Node × (ℕ → Node)) := do
  let x ← sample (unif Node); let v ← each _ fun c : Fin (2 ^ h) => Hash.Table.leaf (oracle e ∘ .inl) x ρ c
  pure (x, fun c => v (.ofNat _ c))
/-- The key that the digests of the signing keys hash is the key of the table. -/
def Links : Prop := ∀ (s : Shape) (X Msg : Type) (g : X → Node) (r : s.Roots) (ρ : Half) (e : JoinedTable.Spot Msg ↪ X) (m : Msg),
  let T := Mount.hung (s := s) (Msg := Msg) (Pk := Str 48) (.trans .inr e) (heads e (s.h - s.g) ρ) (Fin.append ρ)
  fixed g ((fun p => ((T.label p m).1, p.1.1)) <$> T.publish r) =
    fixed g ((fun k => (k.1, k.2.1)) <$> Given.keygen e (s.h - s.g) (fun c => r (.ofNat _ c)) ρ)
/-- At the shapes of 658, 674, 786 and 930 B, with the signing keys at the inputs of ref.py under the salt ρ and the key
ρ ‖ root in their digests, both figures hold. The table's leaves take the same ρ. Meets gives the map e. -/
def Signs : Prop := ∀ (L : ℕ) (ρ : Half),
  (∀ z ∈ [(eights 4, 3069), (eights 3, 3068), (singles 10, 2052)], ∀ e : Point z.1 (Str 48 × Short L) ↪ Bytes,
    (∀ p, e p = p.forget.bytes ρ) → ∃ f : Joined.Spot Bytes ↪ Bytes, ⇑f = Sum.elim Hash.Point.bytes Top.bytes ∧ ∀ s',
      let P := (clocked (oracle e) (.hung (.trans .inr f) (Joined.heads f s') (Fin.append ρ))).forges (rom Bytes)
      Four Sum.isLeft P z.2 ∧ TwentyFour Sum.isLeft P z.2) ∧
  ∀ e : Point (singles 0) (Str 48 × Short L) ↪ Bytes, (∀ p, e p = p.forget.bytes ρ) →
    ∃ f : JoinedTable.Spot Bytes ↪ Bytes, ⇑f = Sum.elim Hash.Point.bytes Top.bytes ∧
      let P := (clocked (oracle e) (.hung (.trans .inr f) (heads f 20 ρ) (Fin.append ρ))).forges (rom Bytes)
      Four Sum.isLeft P 2042 ∧ TwentyFour Sum.isLeft P 2042
/-- Under each salt the chain tree accepts honest proofs, with the hash of the root, the salt, the position, the secret and
the message as output. -/
def Accepts : Prop := ∀ (X Msg : Type) (e : Joined.Spot (Half × Msg) ↪ X) (g : X → Node) s sub seed (ρ : Half) p m,
  let root := Joined.key (M := Id) (g ∘ e) s sub seed; let π := Joined.prove (M := Id) (g ∘ e) s sub seed p
  fixed g ((Joined.salted e s).verify (Fin.append ρ root) (p, m) π) =
    .pure (some (g (e (.inl (.output root (ix p.1) (ix (p.2 + 1)) π.1 (ρ, m))))))
/-- The bounds at the page's numbers: 2^40 tables of 2^20 slots have distinct salts, and the bias of chains of 1,024. -/
def Read : Prop := (∃ salt : Fin (2 ^ 40) → Half, Function.Injective salt) ∧
  (∀ (X Msg : Type) (e : JoinedTable.Spot Msg ↪ X) (n : ℕ) sub salt corrupt, n ≤ 2 ^ 40 → Function.Injective salt →
    Secret (Given.layout e 20 (n := n) sub salt corrupt).sim (1 / 2 ^ 128) ((n * (4 * 2 ^ 20 + 2)) ^ 2 / 2 ^ 257)) ∧
  ∀ (X Msg : Type) [Fintype Msg] (e : Joined.Spot (Half × Msg) ↪ X),
    Bias.Bounds (Joined.salted e ⟨10, 1024, by decide, by decide⟩) 1036 (3 / 2 ^ 256)
/-- Each owner's answer to a request for a proof is accepted, with the output of the game. -/
def Proves : Prop := ∀ (X Msg : Type) (n h : ℕ) (sub : Fin n → ℕ → Half) salt (b : Bool) (u : Fin n) (e : JoinedTable.Spot Msg ↪ X) x,
  (Given.system e h sub salt b).chance (rom X) (fun r z => do
    let v ← (Prod.fst r).elim (pure none) ((JoinedTable.scheme e h 0).verify (z.1 u) x)
    let w ← (Given.system e h sub salt b).output z.1 (u, x) z.2.1; pure (v ≠ none ∧ v = w))
    (fun _ => .ask (.inr (.act (.prove u x ()))) .ret) = 1
/-- If a proof is counted as opening its own input alone, or outputs omit the secret, one call predicts an output. -/
def Tells : Prop := ∀ (X : Type) (sub : Fin 1 → ℕ → Half) salt (e : JoinedTable.Spot Bool ↪ X),
  Witness.Loses { Given.system e 0 sub salt false with opens := fun l y => (.prove y.1 y.2 (), true) ∈ l } 1 ∧
  Witness.Loses { Given.system e 1 sub salt false with
    output := fun pk y _ => some <$> Hash.Table.output (oracle e ∘ .inl) 1 (pk y.1) y.2.1 0 y.2.2 } 1
/-- What a proof and a corruption open, what a corruption returns, and whose salt and roots an owner holds. -/
def Opening : Prop := ∀ (X Msg : Type) (n h : ℕ) (sub : Fin n → ℕ → Half) salt (b : Bool) (u : Fin n) (e : JoinedTable.Spot Msg ↪ X),
  let S := Given.system e h sub salt b
  (∀ x y, S.opens [(.prove u x (), true)] y ↔ y.1 = u ∧ y.2.1 = x.1) ∧ (∀ y, S.opens [(.corrupt u, true)] y ↔ y.1 = u) ∧
  (∀ pk k, S.act pk (.corrupt u) k = pure (if b then some (k u).2 else none, k)) ∧
  Leaves (fun k => (k.1 u).salt = salt u ∧ (k.2 u).2.2 = sub u) S.start
/-- The salt moves from the message to the front of the key. -/
def rekey {L : ℕ} : Joined.Spot (Half × Short L) → Hash.Point (Str 48) Node Bytes ⊕ Top
  | .inl (.salt x) => .inl (.salt x) | .inl (.secret x c) => .inl (.secret x c) | .inl (.step x) => .inl (.step x)
  | .inl (.leaf t c x) => .inl (.leaf t c x) | .inl (.parent l r) => .inl (.parent l r)
  | .inl (.output r c j x m) => .inl (.output (Fin.append m.1 r) c j x m.2) | .inr t => .inr t
/-- Byte strings whose outputs hash the key salt ‖ root meet the premise of `FairSalted`, apart from the signing keys. -/
def Keyed : Prop := ∀ (s : Shape) (L : ℕ) (ρ : Half) (e : Point s (Str 48 × Short L) ↪ Bytes), (∀ p, e p = p.forget.bytes ρ) →
  Finite (Short L) ∧ ∃ f : Joined.Spot (Half × Short L) ↪ Bytes,
    (∀ p, f p = Sum.elim Hash.Point.bytes Top.bytes (rekey p)) ∧ Disjoint (Set.range e) (Set.range f)

theorem links : Links := fun s X Msg g r ρ e m => by
  let S := Sim.fixed (V := fun _ : X => Node) g
  have o := sim_oracle e g
  simp only [heads, Given.keygen, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, Functor.map_map, map_pure]
  rw [fixed_bind, fixed_bind]; congr 1; funext x
  rw [fixed_bind, sim_each S fun _ => Hash.Table.sim_leaf S (H := oracle e ∘ .inl) (H' := (g ∘ e) ∘ .inl) (fun _ => o _) ..,
    PMF.pure_bind, each_id, Hop.fixed_map, S.node (fun _ _ _ _ => sim_oracle _ g _) fun _ => sim_oracle _ g _, PMF.pure_map, fixed_bind,
    Given.sim_key S o, PMF.pure_bind]
  exact congrArg (fun y => PMF.pure (Fin.append _ y, x)) (nodeI_congr _ _ fun c a => by rw [ofNat_val (by simpa using a)]; rfl)
theorem apart {P P' : Type} {e : P ↪ Bytes} {f : P' ⊕ Top ↪ Bytes} (d : Disjoint (Set.range e) (Set.range f)) :
    Disjoint (Set.range e) (Set.range (Function.Embedding.inr.trans f)) :=
  d.mono_right (by rintro _ ⟨x, a⟩; exact ⟨.inr x, a⟩)
theorem signs : Signs := fun L ρ => by
  have : Finite (Short L) := (List.finite_length_le _ L).to_subtype
  refine ⟨fun z hz e h => ?_, fun e h => ?_⟩
  · obtain ⟨f, a, b, c⟩ := (mounts _ _ _ ρ e h).1
    refine ⟨f, a, fun s' => ?_⟩
    have := under_tree.2 _ _ _ _ _ e _ (Joined.heads f s') (Fin.append ρ) (apart b) (c s').1 (c s').2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> exact this
  · obtain ⟨f, a, b, c⟩ := spots 48 16 e h
    have k : ∀ {P : Type} (t : P ↪ Bytes), (∀ p, f (.inl p) ∉ Set.range t) → ∀ h, Off t (heads f h ρ) := fun t o h =>
      .sample_bind fun x => (Sim.off t).bind
        (sim_each (Sim.off t) fun _ => Hash.Table.sim_leaf (Sim.off t) (fun _ => off_call (o _)) ..) fun _ => (Sim.off t).pure _
    exact ⟨f, a, under_tree.2 _ _ _ _ _ e _ (heads f 20 ρ) (Fin.append ρ) (apart b)
      (k e (fun p => Set.disjoint_right.1 b ⟨_, rfl⟩) 20) (k _ c 20)⟩
theorem accepts : Accepts := fun X Msg e g s sub seed ρ p m => by
  intro root π
  refine (Joined.sim_verify (Sim.fixed g) (sim_oracle e g) ..).trans (congrArg PMF.pure ?_)
  rw [Hash.Table.salt_append, Hash.Table.root_append]
  exact Joined.opens.1 _ (g ∘ e) s sub seed p (ρ, m)
theorem read : Read := by
  refine ⟨?_, fun X Msg e n sub salt b hn hs => ?_, fun X Msg _ e => above_salted.1 X Msg e _⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ 40)) (β := Half) (by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num)
    exact ⟨f, f.injective⟩
  · exact_mod_cast above_salted.2.1 X Msg e 20 n sub salt b (by decide) (hn.trans (by norm_num)) hs
theorem start {n} (e : JoinedTable.Spot Msg ↪ X) (h) (sub : Fin n → ℕ → Half) (salt b g) :
    ∃ p : PMF (Fin n → Node), fixed g (Given.system e h sub salt b).start = p.map fun x =>
      (fun u => Given.key (M := Id) (g ∘ e) h (sub u) (salt u) (x u), fun u => ((x u, sub u), x u, sub u)) :=
  ⟨_, (Hop.fixed_map ..).trans
      ((congrArg _ (Joined.fixed_owners g (f := fun u x => (Given.key (M := Id) (g ∘ e) _ (sub u) (salt u) x, x, sub u))
    (fun u x => by rw [fixed_bind, Given.sim_key (Sim.fixed g) (sim_oracle e g), PMF.pure_bind]; rfl) id fun _ _ => id)).trans
    (PMF.map_comp ..))⟩
theorem proves : Proves := fun X Msg n h sub salt b u e x => sure (start e h sub salt b) fun g z => by
  let S := Sim.fixed (V := fun _ : X => Node) g; have o := sim_oracle e g
  refine (Witness.step (S := Given.system e h sub salt b) (a := .prove u x ()) (g := g) (by
    exact S.map _ (S.map _ (JoinedTable.sim_prove S o ..))) ..).trans
        ((seq (by rfl) _).trans ((seq (by exact JoinedTable.sim_verify S o ..) _).trans
    ((seq (by exact S.map _ (Hash.Table.sim_eval S (H' := (g ∘ e) ∘ .inl) (fun _ => o _) ..)) _).trans ?_)))
  have := (Given.opens _ (g ∘ e) h (sub u) (salt u) (z u) x.1 x.2).2
  exact congrArg PMF.pure (eq_true ⟨fun q => (nomatch this.symm.trans q), by simp only [Function.update_self]; exact this⟩)
theorem tells : Tells := fun X sub salt e => ⟨Witness.loses_of Witness.card_node
    (fun k => .ask (.inr (.act (.prove 0 (0, true) ()))) fun π =>
      .ask (.inl (e (.inl (.output (k 0) (ix 0) (ix 1) (π.1.elim 0 (·.1)) false)))) fun y => .ret [((0, 0, false), y)])
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => by
      obtain ⟨_, s⟩ := start e 0 sub salt false g
      exact Witness.from_seed (by exact s) fun x =>
          Witness.win ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩,
  Witness.loses_of Witness.card_node
    (fun k => .ask (.inl (e (.inl (.output (k 0) (ix 0) (ix 1) 0 true)))) fun y => .ret [((0, 0, true), y)])
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g => by
      obtain ⟨_, s⟩ := start e 1 sub salt false g
      exact Witness.from_seed (by exact s) fun x => Witness.win ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩⟩
theorem opening : Opening := fun X Msg n h sub salt b u e => by
  refine ⟨fun x y => ?_, fun y => ?_, fun _ _ => rfl, ?_⟩
  on_goal 3 =>
    exact leaves_bind (leaves_each (P := fun u (k : Hash.Table.Key × Node × (ℕ → Half)) => k.1.salt = salt u ∧ k.2.2 = sub u)
      fun u => leaves_bind (leaves_true _) fun _ _ => leaves_bind (P := fun k : Hash.Table.Key => k.salt = salt u)
        (leaves_bind (leaves_true _) fun _ _ => by exact Hash.Table.salt_append ..) fun _ k => by exact ⟨k, rfl⟩)
      fun _ k => by exact k u
  all_goals simp [List.suffix_cons_iff]
  all_goals aesop
theorem rekey_inj {L : ℕ} : Function.Injective (rekey (L := L)) := by
  rintro ((_|_|_|_|_|⟨r, _, _, _, ⟨a, m⟩⟩)|_) ((_|_|_|_|_|⟨r', _, _, _, ⟨a', m'⟩⟩)|_) k <;> try (cases k <;> rfl)
  simp only [rekey, Sum.inl.injEq, Hash.Point.output.injEq] at k
  obtain ⟨k, rfl, rfl, rfl, l⟩ := k
  have x : a = a' := by simpa only [Hash.Table.salt_append] using congrArg Hash.Table.Key.salt k
  have y : r = r' := by simpa only [Hash.Table.root_append] using congrArg Hash.Table.Key.root k
  rw [x, y, Subtype.ext l]
theorem keyed : Keyed := fun s L ρ e h => by
  obtain ⟨f, a, b, _⟩ := spots 48 32 e h
  exact ⟨(List.finite_length_le _ L).to_subtype, .trans ⟨_, rekey_inj⟩ f, fun p => congrFun a _,
    b.mono_right (by rintro _ ⟨x, k⟩; exact ⟨_, k⟩)⟩
theorem met : Links ∧ Signs ∧ Accepts ∧ Read ∧ Proves ∧ Tells ∧ Opening ∧ Keyed :=
  ⟨links, signs, accepts, read, proves, tells, opening, keyed⟩
end Vrf.Hash.Clock.OneSalt
