import Vrf.Hash.Secrecy.Witness.Controls
import Vrf.Hash.Delay.Witness.Controls
/-! # Pins: what each history opens, an owner that does not erase, broken tables, and honest runs -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Hash.Delay
variable {X : Type}

/-! ## What is open -/
/-- In a chain tree an entry is open just if its owner was corrupted, or proved the position or a later one of its chain. -/
def ChainOpens : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) s n corrupt l (y : Entry s n Msg),
  System.Opened (S := chainSystem e s n corrupt) l y ↔
    (.corrupt y.1, true) ∈ l ∨ ∃ j m, y.2.1.2 ≤ j ∧ (.prove y.1 ((y.2.1.1, j), m) (), true) ∈ l
/-- In a table an entry is open just if its owner was corrupted, or proved its slot. -/
def TableOpens : Prop := ∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) h n corrupt l (y : Fin n × Fin (2 ^ h) × Msg),
  System.Opened (S := Table.system e h n corrupt) l y ↔ (.corrupt y.1, true) ∈ l ∨ ∃ m, (.prove y.1 (y.2.1, m) (), true) ∈ l
/-- With erasure an entry is open just if its owner proved the position or a later one of its chain, or was robbed before it
erased the chain. -/
def ForwardOpens : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) s n l (y : Entry s n Msg),
  System.Opened (S := Forward.system s e n) l y ↔ (∃ j, y.2.1.2 ≤ j ∧ (.prove y.1 (y.2.1.1, j), true) ∈ l) ∨
    ∃ l', (.steal y.1, true) :: l' <:+ l ∧ l'.count (.tick y.1, true) ≤ y.2.1.1
/-- Two chains of length 2. -/
def two : ChainTree.Shape := ⟨1, 2, by decide, by decide⟩
def spot (c j : Fin 2) : two.Pos := (c, j)
variable (e : Point Node Node Bool ↪ X)
/-- After an erasure and a theft the erased chain is closed and the other is open. A theft before the erasure opens both. -/
def Erased : Prop := let Open := System.Opened (S := Forward.system two e 1)
  ∀ j m, ¬ Open [(.steal 0, true), (.tick 0, true)] (0, spot 0 j, m) ∧ Open [(.steal 0, true), (.tick 0, true)] (0, spot 1 j, m) ∧
    Open [(.tick 0, true), (.steal 0, true)] (0, spot 0 j, m)

/-! ## Broken schemes -/
/-- An owner that counts the time and keeps its seeds, in the same game. -/
@[reducible] def keeper : System X fun _ => Node := { Forward.system line e 1 with act := fun
  | _, .tick u, k => pure ((), Function.update k u ((k u).1, { (k u).2 with time := (k u).2.time + 1 }))
  | pk, a, k => (Forward.system line e 1).act pk a k }
def NoErasure : Prop := Loses (keeper e) 2
variable (f : Point Table.Key Half Bool ↪ X)
abbrev slot := Table.scheme f 0
/-- A proof from a table opens the other messages of its slot, and a theft opens all. -/
def TableNeeds : Prop := Loses ((slot f).system ((slot f).lasting 1)) 1 ∧
  Loses ((slot f).system { Table.users f 0 1 true with theft := fun _ => ∅ }) 2
/-- A table whose output omits the secret. -/
@[reducible] def bareSlot : Scheme X fun _ => Node :=
  { slot f with eval := fun pk _ x => some <$> Table.output (oracle f) 0 pk x.1 0 x.2 }
def TableBroken : Prop := Loses ((bareSlot f).system (Table.users f 0 1)) 1

/-! ## Honest runs -/
/-- After one erasure the owner refuses the erased chain, and its proof for another chain is accepted with the output. -/
def Serves : Prop := ∀ (s : ChainTree.Shape) (p p' : s.Pos) m, p.1.1 = 0 → p'.1.1 ≠ 0 → let S := Forward.system s e 1
  S.chance (rom X) (fun (π : Option ChainTree.Proof × Option ChainTree.Proof) z => do
      let v ← π.2.elim (pure none) (ChainTree.verify (oracle e) s (z.1 0) p' m)
      let y ← S.output z.1 (0, p', m) z.2.1
      pure (π.1 = none ∧ v ≠ none ∧ v = y))
    (fun _ => .ask (.inr (.act (.tick 0))) fun _ => .ask (.inr (.act (.prove 0 p))) fun π =>
      .ask (.inr (.act (.prove 0 p'))) fun π' => .ret (π, π')) = 1
/-- A yes counts just where the public data meet the condition. The condition on salts holds for one key, fails for equal keys,
and fails rarely for honest keys. -/
def Salts : Prop := (∀ (K Q : Type) (R : Q → Type) C (A : K → Prog Q R Prop) k,
    (C k → only C A k = A k) ∧ (¬ C k → only C A k = (fun _ => False) <$> A k)) ∧
  (∀ k : Fin 1 → Table.Key, Apart k) ∧ (∀ k : Table.Key, ¬ Apart fun _ : Fin 2 => k) ∧
  ∀ h ≤ 32, ∀ n ≤ 2 ^ 128, (Table.system f h n true).real (rom X) (fun k => pure (¬ Apart k)) ≤
    (n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 128

theorem mem_suffix {α : Type} {a : α} {l : List α} : (∃ l', a :: l' <:+ l) ↔ a ∈ l :=
  ⟨fun ⟨_, h⟩ => h.subset (.head _), fun h => by obtain ⟨p, q, rfl⟩ := List.append_of_mem h; exact ⟨q, List.suffix_append ..⟩⟩
theorem opened_users {Q : Type} {R : Q → Type} (S : Scheme Q R) (U : S.Users) (h : ∀ T, U.theft T = .univ) (l y) :
    System.Opened (S := S.system U) l y ↔
      (.corrupt y.1, true) ∈ l ∨ ∃ x a, (.prove y.1 x a, true) ∈ l ∧ (x = y.2 ∨ U.shows x y.2) :=
  ⟨fun ⟨_, s, o⟩ => o.imp (fun ⟨_, a, _⟩ => mem_suffix.1 ⟨_, a.trans s⟩) fun ⟨x, a, b, c⟩ => ⟨x, a, s.subset b, c⟩,
    fun o => ⟨l, List.suffix_refl l, o.imp_left fun a => (mem_suffix.2 a).imp fun _ b => ⟨b, h _ ▸ trivial⟩⟩⟩
theorem chainOpens : ChainOpens := fun _ _ e s n c l ⟨u, ⟨a, b⟩, m⟩ => (opened_users _ _ (fun _ => rfl) ..).trans (or_congr_right
  ⟨by rintro ⟨⟨⟨_, j⟩, m'⟩, _, x, y | ⟨rfl, y⟩⟩; exacts [by cases y; exact ⟨_, _, le_rfl, x⟩, ⟨j, m', y, x⟩],
    fun ⟨_, _, y, x⟩ => ⟨_, _, x, .inr ⟨rfl, y⟩⟩⟩)
theorem tableOpens : TableOpens := fun _ _ e h n c l ⟨u, a, m⟩ => (opened_users _ _ (fun _ => rfl) ..).trans (or_congr_right
  ⟨by rintro ⟨⟨_, m'⟩, _, x, y | rfl⟩; exacts [by cases y; exact ⟨_, x⟩, ⟨m', x⟩], fun ⟨_, x⟩ => ⟨_, _, x, .inr rfl⟩⟩)
theorem forwardOpens : ForwardOpens := fun _ _ e s n l ⟨u, ⟨a, b⟩, m⟩ => by
  constructor
  · rintro ⟨_ | ⟨⟨⟨_, _, j⟩ | _ | _, _ | _⟩, l'⟩, x, o⟩ <;> try exact o.elim
    · obtain ⟨rfl, rfl, y⟩ := o; exact .inl ⟨j, y, mem_suffix.1 ⟨_, x⟩⟩
    · obtain ⟨rfl, y⟩ := o; exact .inr ⟨_, x, y⟩
  · rintro (⟨j, y, x⟩ | ⟨l', x, y⟩)
    · obtain ⟨l', x⟩ := mem_suffix.2 x; exact ⟨_, x, rfl, rfl, y⟩
    · exact ⟨_, x, rfl, y⟩
theorem erased : Erased e := fun j m => by
  simp only [forwardOpens _ _ e two 1]
  simp [List.suffix_cons_iff, spot]
theorem start_forward (s) (g : X → Node) : fixed g (Forward.system s e 1).start = (unif (Fin 1 → Node)).map fun x =>
    (fun u => (Forward.keygen (M := Id) (g ∘ e) s (x u)).pk, fun u => (x u, Forward.keygen (M := Id) (g ∘ e) s (x u))) :=
  (Hop.fixed_map ..).trans ((congrArg _ (fixed_each g (f := fun x => (x, Forward.keygen (M := Id) (g ∘ e) s x)) (fun x => by
    rw [Hop.fixed_map, Forward.sim_keygen (Sim.fixed g) (fixed_oracle e g), PMF.pure_map]) 1)).trans (PMF.map_comp ..))
theorem step {S : System X fun _ => Node} {g : X → Node} {pk σ l a r σ'} (h : fixed g (S.act pk a σ) = .pure (r, σ')) {α β}
    (k : S.Ans a → Prog _ (Two (fun _ : X => Node) S.Reply) α) (w : α × S.State → Prog X (fun _ => Node) β) :
    fixed g ((Prog.ask (.inr (.act a)) k).serve S.host (pk, σ, l) >>= w) =
      fixed g ((k r).serve S.host (pk, σ', ⟨.act a, r⟩ :: l) >>= w) := by
  show fixed g ((S.host (.inr (.act a)) _ >>= fun y => (k y.1).serve S.host y.2) >>= w) = _
  rw [LawfulMonad.bind_assoc, fixed_bind, System.host, Hop.fixed_map, h, PMF.pure_map, PMF.pure_bind]
theorem update_one {β : Type} (k : Fin 1 → β) (b) : Function.update k 0 b = fun _ => b := funext fun u => by
  rw [Subsingleton.elim u 0, Function.update_self]
theorem noErasure : NoErasure e := loses_of card_node
  (fun k => .ask (.inr (.act (.tick 0))) fun _ => .ask (.inr (.act (.steal 0))) fun z =>
    .ask (.inl (e (.secret ((z.kept.lookup 1).getD 0) (ix 0)))) fun x =>
    .ask (.inl (e (.output (k 0) (ix 0) (ix 2) x true))) fun y => .ret [((0, pos 1, true), y)])
  (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩)
  fun g => from_seed (S := keeper e) (start_forward e line g) fun x =>
    (step (S := keeper e) (a := .tick 0) (r := ()) (σ' := fun _ => (x 0, { Forward.keygen (M := Id) (g ∘ e) line (x 0) with time := 1 }))
      (congrArg (fun σ => PMF.pure ((), σ)) (update_one ..)) ..).trans (win ⟨⟨fun a => by
      have := (forwardOpens _ _ e line 1 [(.steal 0, true), (.tick 0, true)] (0, pos 1, true)).1 a
      simp [List.suffix_cons_iff, pos] at this, by simp⟩, rfl⟩)
theorem start_slot (g : X → Node) :
    fixed g ((fun k => (fun i => (k i).1, fun i => ((k i).2, (k i).2))) <$> each 1 fun _ => (slot f).keygen) =
    (unif (Fin 1 → Node)).map fun x => (fun i => Hash.Table.key (M := Id) (g ∘ f) 0 (x i), fun i => (x i, x i)) := by
  rw [Hop.fixed_map, show fixed g (each 1 fun _ => (slot f).keygen) = _ from fixed_each g
    (f := fun x => (Hash.Table.key (M := Id) (g ∘ f) 0 x, x)) (fun x => by
      rw [fixed_bind, Hash.Table.sim_key (Sim.fixed g) (fixed_oracle f g), PMF.pure_bind]; rfl) 1, PMF.map_comp]; rfl
theorem tableNeeds : TableNeeds f := ⟨loses_of card_node
  (fun k => .ask (.inr (.act (.prove 0 (0, true) ()))) fun π =>
    .ask (.inl (f (.output (k 0) (ix 0) (ix 1) (π.1.elim 0 (·.1)) false))) fun y => .ret [((0, 0, false), y)])
  (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => from_seed (start_slot f g) fun x => win
    ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩, loses_of card_node
  (fun k => .ask (.inr (.act (.corrupt 0))) fun z => .ask (.inl (f (.secret (z.getD 0) (ix 0)))) fun x =>
    .ask (.inl (f (.output (k 0) (ix 0) (ix 1) (cut 16 x) true))) fun y => .ret [((0, 0, true), y)])
  (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) fun g => from_seed (start_slot f g) fun x => win
    ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩⟩
theorem tableBroken : TableBroken f := loses_of card_node
  (fun k => .ask (.inl (f (.output (k 0) (ix 0) (ix 1) 0 true))) fun y => .ret [((0, 0, true), y)])
  (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g => from_seed (start_slot f g) fun x => win
    ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩
theorem serves : Serves e := by
  intro s p p' m hp hp' S
  rw [System.chance, Env.Pr, rom, Env.law_random, lazy_of_fixed _ (p' := pure True) fun g => from_seed (start_forward e s g) fun x => ?_]
  · simp [lazy_pure]
  obtain ⟨π, a, b⟩ := (Forward.hands _ (g ∘ e) s (x 0) 1 p').2.2 (by omega)
  have n := (Forward.hands _ (g ∘ e) s (x 0) 1 p).2.1 (by omega)
  replace b := b p' m rfl le_rfl
  rw [Nat.sub_self, show (ChainTree.down (M := Id) (g ∘ e) 0 π.1, π.2) = π from rfl] at b
  have pv (k) (p : s.Pos) : fixed g (Forward.prove (oracle e) s k p) = .pure (Forward.prove (M := Id) (g ∘ e) s k p) :=
    (Sim.fixed g).ite ((Sim.fixed g).map _ (Forward.sim_secret _ (fixed_oracle e g) ..)) rfl
  have tk (k) : fixed g (Forward.tick (oracle e) s k) = .pure (Forward.tick (M := Id) (g ∘ e) s k) :=
    (Sim.fixed g).map _ (Forward.sim_keep _ (fixed_oracle e g) ..)
  have pk := (Forward.hands _ (g ∘ e) s (x 0) 1 p).1
  simp only [Function.iterate_one] at n a b pk
  rw [show x = fun _ => x 0 from funext fun u => congrArg x (Subsingleton.elim ..)]
  beta_reduce
  generalize x 0 = z at *
  generalize Forward.keygen (M := Id) (g ∘ e) s z = k at *
  replace tk := tk k
  generalize Forward.tick (M := Id) (g ∘ e) s k = k' at *
  refine (step (S := S) (r := ()) (σ' := fun _ => (z, k')) ((Hop.fixed_map ..).trans ?_) ..).trans
    ((step (S := S) (r := none) (σ' := fun _ => (z, k')) ((Hop.fixed_map ..).trans ?_) ..).trans
    ((step (S := S) (r := some π) (σ' := fun _ => (z, k')) ((Hop.fixed_map ..).trans ?_) ..).trans
    ((fixed_bind g (ChainTree.verify (oracle e) s k.pk p' m π) _).trans ?_)))
  · rw [tk, PMF.pure_map, update_one]
  · rw [pv, PMF.pure_map, n]
  · rw [pv, PMF.pure_map, a]
  rw [ChainTree.sim_verify (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind, fixed_bind,
    show fixed g (S.output ..) = .pure _ from (fixed_bind ..).trans (by
      rw [Forward.sim_secret (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl), PMF.pure_bind]
  rw [pk] at b
  rw [b]
  exact congrArg PMF.pure (eq_true ⟨rfl, nofun, rfl⟩)
theorem salts : Salts f := by
  refine ⟨fun _ _ _ C A k => ⟨fun h => by simp only [only, h, true_and]; exact id_map _, fun h => by simp only [only, h, false_and]⟩,
      fun _ _ _ _ => Subsingleton.elim .., fun _ a => absurd (@a 0 1 rfl) (by decide), fun h hh n hn => ?_⟩
  have a := (le_abs_self _).trans ((merkle _ _ f h n true hh hn).ideal (fun k => pure (¬ Apart k)) 0 0 0
    ((playsAll ..).1 _ 0 fun _ => trivial)).2
  obtain ⟨ok, fit⟩ : (Table.family f h n true).Ok 1 1 ∧ _ := ⟨Table.ok_of hh (Delay.Witness.pr_le_one ..)
    ⟨zero_le_one, fun _ _ _ => Delay.Witness.pr_le_one ..⟩, Table.fits (strict := true) true⟩
  have c : pr ((Table.layout f h n true).F.ideal ((Table.layout f h n true).code.run (fun k => pure (¬ Apart k)) ())) (·.1) ≤ _ :=
    le_trans (le_of_eq ?_) (pr_birthday spread_half (fun u : Fin n => (u, (.salt : Table.Name h))) fun _ _ a => congrArg Prod.fst a)
  · rw [rom, ideal_eq (Λ := Table.layout f h n true) ok fit] at a
    simp only [rom, Nat.cast_zero, zero_mul, Real.sqrt_zero, Fintype.card_fin] at a c ⊢
    linarith
  rw [pr_mean, pr_mean, mean_ideal]
  refine congrArg _ (mean_congr _ fun w _ => ?_)
  obtain ⟨T, -, x⟩ := serve_run fit (h := (Table.layout f h n true).F.delayed w) (v := w) fun _ _ => rfl
  rw [x]
  refine (mean_pure (¬ Apart (Table.key w), T) _).trans ?_
  simp only [Apart, Table.salt_key]
theorem pins : ChainOpens ∧ TableOpens ∧ ForwardOpens ∧ Erased e ∧ NoErasure e ∧ TableNeeds f ∧ TableBroken f ∧ Serves e ∧ Salts f :=
  ⟨chainOpens, tableOpens, forwardOpens, erased e, noErasure e, tableNeeds f, tableBroken f, serves e, salts f⟩
end Vrf.Hash.Secrecy.Witness
