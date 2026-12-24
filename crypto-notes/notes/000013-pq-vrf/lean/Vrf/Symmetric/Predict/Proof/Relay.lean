import Vrf.Symmetric.Predict.Statement
import Vrf.Symmetric.Ideal.Proof.Gap
import Vrf.Qrom.Proof.KeyedSearch.Glue
/-! # The owner on keyed calls, with checks that read the permutation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Ideal.Predict
open Classical Common Quantum Vrf.Core Qrom Function Vole
open scoped ENNReal
variable {Z G K A Pk α β : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) {Seen : Pk → Type}
  (see : Option (M.Key × A) → (p : Pk) → Seen p)

theorem counted_wide {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool}
    {host : β → (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {j q d h n} (k : ℕ) (c : Counted a o j q d h p)
    (pw : ∀ y x s, a x → ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host y x s = (·, s) <$> g)
    (u : ∀ y x s, Law.Calls o' (host y x s) (k * (o x).toNat)) {pre : Prog Q' R' β} (hp : Law.Calls o' pre n) (st : β → σ) :
    Counted a' o' j q d (n + k * h) (pre >>= fun y => (·, y) <$> p.serve (host y) (st y)) := by
  obtain ⟨B, m, e⟩ := c
  have key (y : β) {t : Tree B.S Q R α} {q d h} (ht : t.Caps o (Reads a o · j) q d h) (s : σ) :
      (t.serve (host y) (fun a s => .ret ((a, s), y)) s).Caps o' (Reads a' o' · j) q d (k * h) := by
    induction t generalizing q d h s with
    | ret a => trivial
    | draw p k ih => exact fun b hb => ih b (ht b hb) s
    | ask x f ih =>
      exact caps_after.2 (Law.spends_of_calls (u y x s) (Nat.mul_le_mul_left _ ht.1) fun r m hm =>
        (ih r.1 (ht.2 _) r.2).mono (fun _ u => u) le_rfl le_rfl (by rw [Nat.mul_sub]; exact hm))
    | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
    | layer l f k ih => exact ⟨fun x => by simpa only [mul_one] using (Reads.served (pw y) (ht.1 x)).2 s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
  refine counted_tree (t := after pre fun y => (B.tree ()).serve (host y) (fun a s => .ret ((a, s), y)) (st y)) m.1
    (caps_after.2 (Law.spends_of_calls hp (Nat.le_add_right _ _) fun y k hk =>
      (key y (m.2 ()) _).mono (fun _ u => u) le_rfl le_rfl (by omega))) fun τ g t => ?_
  rw [shadow_after, ← bind_eq, lawWith_seq, lawWith_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [← (shadow_serve _ (m.2 ()) (fun f v => (Reads.served (pw y.1) v).1) _ _).lawWith_eq, ← bind_eq, lawWith_map,
    lawWith_seq, lawWith_serve, lawWith_serve, e]
  rfl
/-- A test, or a check (h, y) at a point. -/
abbrev Raw := Pk ⊕ M.X × M.X
abbrev Saw (Seen : Pk → Type) : Raw (Pk := Pk) M → Type := Two Seen fun _ => Bool
abbrev No : Empty → Type := fun _ => Unit
abbrev nans : (a : Empty) → No a := fun _ => ()
def blank : Option M.Key → (p : Raw M) → Saw M Seen p := fun _ => fun | .inl p => see none p | .inr _ => false
def probes : Keyed.Probes (One M) (M.Key × A) (Saw M Seen) where
  look s := fun | .inl _ => ⟨(), 0⟩ | .inr g => ⟨(), g.1 + M.inn s.1⟩
  mute l := fun | .inl _ => False | .inr g => ∃ r ∈ l, r.1.z = fun s => g.1 + M.inn s.1
  test o := fun | .inl p => see (o.map (·.1)) p | .inr g => o.elim false fun s => decide (s.2.2 + M.out s.1.1 = g.2)
abbrev KCall' (A Pk : Type) := Keyed.Call (One M) (M.Key × A) (Raw (Pk := Pk) M) (Z ⊕ G)
abbrev KProg' (A : Type) (Seen : Pk → Type) := Prog (KCall' M A Pk) (Keyed.Call.Reply (Saw M Seen) (Two V RG))
def wide (c : Keyed.Req (One M) M.Key) : Keyed.Req (One M) (M.Key × A) := ⟨c.key, fun s => c.z s.1, fun s => c.lam s.1, fun s => c.turn s.1⟩
def widen (l : Keyed.Log (One M) M.Key) : Keyed.Log (One M) (M.Key × A) := l.map fun r => ⟨wide M r.1, r.2⟩
/-- Calls on the key as calls on both secrets, where the permutation is shown less y. -/
def lift (y : M.X) : (c : KCall M (Raw (Pk := Pk) M)) → KProg' M A Seen (c.Reply (Saw M Seen) (Two V RG))
  | .fwd k a => .ask (.fwd k a) .ret | .inv k a => .ask (.inv k a) .ret | .side x => .ask (.side x) .ret
  | .test (.inl p) => .ask (.test (.inl p)) .ret | .test (.inr g) => .ask (.test (.inr (g.1, g.2 + y))) .ret
  | .keyed n c => .ask (.keyed n fun i => wide M (c i)) .ret
variable (pk : M.S × M.R) (p : Prog _ (Rep M No (Saw M Seen)) α)
def player' : KProg' M A Seen ((α × M.X × St M No (Saw M Seen)) × M.X × (M.Key → M.X) × M.X) :=
  (head M pk).via (lift M 0) >>= fun y => (·, y) <$> p.serve (fun c s => (relay' M nans pk c s).via (lift M s.1)) (y.2.2, [], [])
/-- The owner on a drawn permutation. Checks at the point c and at requested points fail. -/
def mid (c : M.X) (P : Equiv.Perm M.X) (b : Bool) (k : M.Key × A) : (x : M.Call ⊕ Ask M Empty (Raw M)) → St M No (Saw M Seen) →
    Prog (Z ⊕ G) (Two V RG) (Rep M No (Saw M Seen) x × St M No (Saw M Seen))
  | .inr (.peek (.inl t)), s => pure (see (if b then some k else none) t, s)
  | .inr (.peek (.inr t)), s => pure (decide (b ∧ t.1 ≠ c ∧ (∀ e ∈ s.1, e.2.1 ≠ t.1) ∧ P (t.1 + M.inn k.1) + M.out k.1 = t.2), s)
  | x, s => below M nans (M.inputAt pk) (blank M see) P (if b then some k.1 else none) x s
theorem mid_false (c P k) : mid M see pk c P false k = below M nans (M.inputAt pk) (blank M see) P none := by
  funext x s
  rcases x with x | x | x | t | t <;> rfl
abbrev host' (b P k) (x : KCall' M A Pk) (l) := Keyed.host (RG := Two V RG) ((probes M see).at P l) b P k x l
variable [Fintype A] [Nonempty A]
theorem up_host' (b P k l y) (u : Prog (Z ⊕ G) (Two V RG) β) :
    ((u.via (up M)).via (lift M y)).serve (host' M see b P k) l = (·, l) <$> u := by
  induction u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem relay_host' (b : Bool) (P k c t y) (s : St M No (Saw M Seen)) :
    (p.serve (fun c s => (relay' M nans pk c s).via (lift M s.1)) (y, s)).serve (host' M see b P k)
      (widen M (first M (c, t, y) :: s.1.map (logged M y))) =
      (fun r => ((r.1, y, r.2), widen M (first M (c, t, y) :: r.2.1.map (logged M y)))) <$>
        p.serve (mid M see pk c (shift M (P ()) y) b k) s := by
  rw [serve_serve_pair, show (((y, s), widen M (first M (c, t, y) :: s.1.map (logged M y))) : (M.X × St M No (Saw M Seen)) × _) =
    (fun s : St M No (Saw M Seen) => ((y, s), widen M (first M (c, t, y) :: s.1.map (logged M y)))) s from rfl,
    ← serve_abs (h := mid M see pk c (shift M (P ()) y) b k)
      (fun s : St M No (Saw M Seen) => ((y, s), widen (A := A) M (first M (c, t, y) :: s.1.map (logged M y)))) fun x e => ?_]
  · simp only [Functor.map_map]
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x | x
  iterate 3 rfl
  · simp only [relay', relay, below, owner, mid]
    split
    · rfl
    · simp only [via_self, _root_.map_bind, via_bind, via_map, serve_seq, up_host', bind_map_left]
      refine congrArg _ (funext fun h => ?_)
      cases b
      · refine congrArg (Prog.draw _) (funext fun y => ?_)
        show Prog.ret _ = Prog.ret _
        simp [logged, widen]
      · show Prog.ret _ = Prog.ret _
        simp [logged, widen, wide, shift, add_sub_assoc, sub_add_eq_add_sub]
  · exact a.elim
  · cases b
    · rfl
    · show Prog.ret _ = Prog.ret _
      simp [Keyed.Probes.at, probes]
  · show Prog.ret _ = Prog.ret _
    congr 3
    cases b
    · simp [Keyed.Probes.at, probes]
    have k₀ : M.Key × A := k
    have m : (probes M see).mute (widen M (first M (c, t, y) :: e.1.map (logged M y))) (.inr (x.1, x.2 + y)) ↔
        ¬ (x.1 ≠ c ∧ ∀ a : M.In × M.X × M.X, a ∈ e.1 → a.2.1 ≠ x.1) := by
      have (a b : M.X) : ((fun s : M.Key × A => a + M.inn s.1) = fun s => b + M.inn s.1) ↔ a = b :=
        ⟨fun h => add_right_cancel (congrFun h k₀), fun h => h ▸ rfl⟩
      simp only [probes, widen, List.map_cons, List.map_map, List.exists_mem_cons_iff, comp_def, wide, first, logged, this,
        not_and_or, not_not, not_forall, exists_prop, eq_comm (a := c)]
      exact or_congr_right ⟨fun ⟨_, h, z⟩ => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact ⟨a, ha, (this ..).1 z⟩,
        fun ⟨a, ha, z⟩ => ⟨_, List.mem_map_of_mem ha, (this ..).2 z⟩⟩
    simp only [Keyed.Probes.at, if_true, Option.bind_some, m]
    by_cases u : x.1 ≠ c ∧ ∀ a : M.In × M.X × M.X, a ∈ e.1 → a.2.1 ≠ x.1
    · rw [if_neg (not_not.2 u)]
      refine Prod.ext (decide_eq_decide.2 ⟨fun z => ?_, fun z => ⟨trivial, u.1, u.2, ?_⟩⟩) rfl
      · simpa [probes, Keyed.entry, shift, sub_add_eq_add_sub, sub_eq_iff_eq_add] using z.2.2.2
      · simpa [probes, Keyed.entry, shift, sub_add_eq_add_sub, sub_eq_iff_eq_add] using z
    · rw [if_pos u]; exact Prod.ext (decide_eq_false fun z => u ⟨z.2.1, z.2.2.1⟩) rfl
theorem game_eq' (b : Bool) : (probes M see).game (unif (M.Key × A)) b (player' M pk p) = (do
    let k ← sample (unif (M.Key × A)); let P ← sample (unif (Unit → Equiv.Perm M.X))
    let c ← M.hash (M.seedAt pk.1); let t ← M.target pk
    let y ← (if b then pure (P () (c + M.inn k.1) - t k.1) else coin M :)
    (fun r => ((((r.1, y, r.2), c, t, y), k, widen M (first M (c, t, y) :: r.2.1.map (logged M y))), P)) <$>
      p.serve (mid M see pk c (shift M (P ()) y) b k) ([], [])) := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  refine congrArg₂ Prog.draw (by congr; exact Subsingleton.elim _ _) (funext fun P => ?_)
  show _ >>= _ = _ >>= _
  simp only [player', head, via_bind, serve_seq, up_host', bind_map_left, LawfulMonad.bind_assoc, Common.serve_map]
  refine congrArg _ (funext fun c => congrArg _ (funext fun t => ?_))
  have e (y) (l) (hl : l = widen M [first M (c, t, y)]) : ((p.serve (fun c s => (relay' M nans pk c s).via (lift M s.1)) (y, [], [])).serve
      (host' M see b P k) l >>= fun a => pure (((a.1, c, t, y), k, a.2), P)) =
      (fun r => ((((r.1, y, r.2), c, t, y), k, widen M (first M (c, t, y) :: r.2.1.map (logged M y))), P)) <$>
      p.serve (mid M see pk c (shift M (P ()) y) b k) ([], []) := by
    rw [hl]; erw [relay_host' M see pk p b P k c t y ([], [])]
    simp only [bind_pure_comp, Functor.map_map]
  cases b
  · exact congrArg (Prog.draw _) (funext fun y => e (y 0) _ (by simp [first, widen]))
  · rw [sub_eq_add_neg]; exact e _ _ (by simp [first, widen, wide])
variable {M pk p}
omit [Fintype A] [Nonempty A] in
theorem lift_calls {o : KCall M (Raw (Pk := Pk) M) → Bool} {o' : KCall' M A Pk → Bool} (y)
    (h : ∀ x, Law.Calls o' (lift (Seen := Seen) M y x) (o x).toNat) {u : KProg M (Saw M Seen) β} {n} (hu : Law.Calls o u n) :
    Law.Calls o' (u.via (lift M y)) n := by
  induction u generalizing n with
  | ret => trivial
  | draw w k ih => exact fun b hb => ih b (hu b hb)
  | ask x k ih => exact lawCalls_mono (lawCalls_bind (h x) fun r => ih r (hu.2 r)) (by have := hu.1; omega)
omit [Fintype A] [Nonempty A] in
theorem lift_one (y) (x) : Law.Calls Keyed.Call.counted (lift (A := A) (Seen := Seen) M y x) (Keyed.Call.counted x).toNat ∧
    Law.Calls Keyed.Call.batch (lift (A := A) (Seen := Seen) M y x) (Keyed.Call.batch x).toNat := by
  rcases x with _ | _ | (_ | _) | _ | _ <;> exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
omit [Fintype A] [Nonempty A] in
theorem player_counted' {j q d h} (c : Counted mark onP j q d h p) :
    Counted (Keyed.Call.oracle fun _ => true) Keyed.Call.counted j q d h (player' (A := A) M pk p) := by
  have hd : Law.Calls Keyed.Call.counted (head (Seen := Saw M Seen) M pk) 0 :=
    Modes.calls_seq (up_calls _ (fun _ => rfl) _) le_rfl fun _ => Modes.calls_seq (up_calls _ (fun _ => rfl) _) le_rfl fun _ =>
      ⟨le_rfl, fun _ => trivial⟩
  have := counted_wide (host := fun _ c s => (relay' M nans pk c s).via (lift (A := A) M s.1)) 1 c (a' := Keyed.Call.oracle fun _ => true)
    (fun _ x s hx => ?_) (fun _ x s => (one_mul (onP x).toNat).symm ▸ lift_calls _ (fun x => (lift_one _ x).1)
      (relay_calls nans pk _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) (fun _ => le_rfl) x s))
    (lift_calls 0 (fun x => (lift_one _ x).1) hd) fun y => (y.2.2, [], [])
  · rwa [Nat.zero_add, one_mul] at this
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x | x
  · exact ⟨.ask (.side z) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.inv () _) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.fwd () _) fun b => .ret (b - s.1), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases hx
  · exact ⟨.ask (.test (.inl x)) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.test (.inr (x.1, x.2 + s.1))) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
omit [Fintype A] [Nonempty A] in
theorem player_batches' {n} (c : Law.Calls req p n) : Law.Calls Keyed.Call.batch (player' (A := A) M pk p) (n + 1) :=
  Modes.calls_seq (lift_calls 0 (fun x => (lift_one _ x).2) (head_calls pk _ fun _ => rfl)) (Nat.le_add_left _ _) fun _ =>
    Law.calls_map.2 (Modes.calls_serve (fun x s => lift_calls _ (fun x => (lift_one _ x).2)
      (relay_calls nans pk _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) (fun _ => le_rfl) x s)) c _)
end Vrf.Symmetric.Ideal.Predict
