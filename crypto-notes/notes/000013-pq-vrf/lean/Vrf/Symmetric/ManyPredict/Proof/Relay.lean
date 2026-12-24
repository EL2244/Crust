import Vrf.Symmetric.ManyPredict.Statement
import Vrf.Symmetric.ManyIdeal.Proof.Gap
import Vrf.Symmetric.Predict.Proof.Top
import Vrf.Qrom.Played
/-! # The owners on keyed calls, with checks that read the permutation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Ideal.Many.Predict
open Classical Common Qrom Function Vole
open Vrf.Core hiding Played
open Ideal.Predict (No nans)
open scoped ENNReal
variable {Z G K A Pk α β : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) (m : ℕ) {Seen : Pk → Type}

theorem played_wide {I J U Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool}
    {host : U → (x : Q) → σ → Prog Q' R' (R x × σ)} {p : I → Prog Q R α} {j q d h n n'} (k : ℕ) (c : Played a o j q d h p) (inp : U → I)
    (pw : ∀ y x s, a x → ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host y x s = (·, s) <$> g)
    (u : ∀ y x s, Law.Calls o' (host y x s) (k * (o x).toNat)) {pre : J → Prog Q' R' U} (hp : ∀ i, Law.Calls o' (pre i) n) (st : U → σ)
    {fin : U → α × σ → Prog Q' R' β} (hf : ∀ y r, Law.Calls o' (fin y r) n') :
    Played a' o' j q d (n + (k * h + n')) fun i => pre i >>= fun y => (p (inp y)).serve (host y) (st y) >>= fin y := by
  obtain ⟨B, w, e⟩ := c
  have key (y) {t : Quantum.Tree B.S Q R α} {q d h} (ht : t.Caps o (Reads a o · j) q d h) (s : σ) :
      (t.serve (host y) (fun a s => fin y (a, s)) s).Caps o' (Reads a' o' · j) q d (k * h + n') := by
    induction t generalizing q d h s with
    | ret a => exact Quantum.caps_after.2 (Law.spends_of_calls (hf ..) (Nat.le_add_left ..) fun _ _ _ => trivial)
    | draw p k ih => exact fun b hb => ih b (ht b hb) s
    | ask x f ih =>
      have := Nat.mul_le_mul_left k ht.1
      exact Quantum.caps_after.2 (Law.spends_of_calls (u y x s) (by omega) fun r m hm =>
        (ih r.1 (ht.2 _) r.2).mono (fun _ u => u) le_rfl le_rfl (by rw [Nat.mul_sub]; omega))
    | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
    | layer l f k ih => exact ⟨fun x => by simpa only [mul_one] using (Reads.served (pw y) (ht.1 x)).2 s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
  refine ⟨⟨B.S, B.start, fun i => Quantum.after (pre i) fun y => (B.tree (inp y)).serve (host y) (fun a s => fin y (a, s)) (st y)⟩, ⟨w.1, fun i =>
    Quantum.caps_after.2 (Law.spends_of_calls (hp i) (Nat.le_add_right _ _) fun y k hk =>
      (key y (w.2 _) _).mono (fun _ u => u) le_rfl le_rfl (by omega))⟩, fun i τ g t => ?_⟩
  rw [Quantum.Attacker.shadow, Quantum.shadow_after, ← bind_eq, lawWith_seq, lawWith_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [← (Quantum.shadow_serve _ (w.2 _) (fun f v => (Reads.served (pw y.1) v).1) _ _).lawWith_eq, ← bind_eq,
    lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve, e _]
  rfl
/-- A test, or a check (i, h, y) at a point. -/
abbrev Raw (Pk : Type) := Pk ⊕ Fin m × M.X × M.X
abbrev Saw (Seen : Pk → Type) : Raw M m Pk → Type := Two Seen fun _ => Bool
abbrev Low (Seen : Pk → Type) := Prog (M.Call ⊕ Ask (pool M m) Empty (Raw M m Pk)) (Rep (pool M m) No (Saw M m Seen))
abbrev State (Seen : Pk → Type) := St (pool M m) No (Saw M m Seen)
abbrev KProg' (A : Type) (Seen : Pk → Type) := Prog (Keyed.Call (One M) (Sec M m × A) (Raw M m Pk) (Z ⊕ G)) (Keyed.Call.Reply (Saw M m Seen) (Two V RG))
variable {M m} (see : Option (Sec M m × A) → (p : Pk) → Seen p) (e : M.R ≃ M.X)
def blank : Option (Sec M m) → (p : Raw M m Pk) → Saw M m Seen p := fun _ => fun | .inl p => see none p | .inr _ => false
def probes : Keyed.Probes (One M) (Sec M m × A) (Saw M m Seen) where
  look s := fun | .inl _ => ⟨(), 0⟩ | .inr g => ⟨(), g.2.1 + M.inn (s.1 g.1)⟩
  mute l := fun | .inl _ => False | .inr g => ∃ r ∈ l, r.1.z = fun s => g.2.1 + M.inn (s.1 g.1)
  test o := fun | .inl p => see (o.map (·.1)) p | .inr g => o.elim false fun s => decide (s.2.2 + M.out (s.1.1 g.1) = g.2.2)
def wide (c : Keyed.Req (One M) (Sec M m)) : Keyed.Req (One M) (Sec M m × A) := ⟨c.key, fun s => c.z s.1, fun s => c.lam s.1, fun s => c.turn s.1⟩
def widen (l : Keyed.Log (One M) (Sec M m)) : Keyed.Log (One M) (Sec M m × A) := l.map fun r => ⟨wide r.1, r.2⟩
def lift : (c : Keyed.Call (One M) (Sec M m) (Raw M m Pk) (Z ⊕ G)) → KProg' M m A Seen (c.Reply (Saw M m Seen) (Two V RG))
  | .fwd k a => .ask (.fwd k a) .ret | .inv k a => .ask (.inv k a) .ret | .side x => .ask (.side x) .ret
  | .test p => .ask (.test p) .ret | .keyed n c => .ask (.keyed n fun i => wide (c i)) .ret
variable (B : Pks M m → Low M m Seen α)
abbrev Start (M : Mode V RG K) (m : ℕ) := (Fin m → M.S) × Pre M m × (Fin m → M.X)
def player' : KProg' M m A Seen ((α × State M m Seen) × Start M m) :=
  (sample (unif _) >>= fun s => (s, ·) <$> (head e s).via lift) >>= fun y =>
    (B (named e y.1 y.2.2)).serve (fun c s => (relay nans (named e y.1 y.2.2) c s).via lift) ([], []) >>= fun r => pure (r, y)
/-- The point h is that of the owner's seed, or of a request to that owner. -/
def Used (c : Fin m → M.X) (l : Cache M m) (i : Fin m) (h : M.X) : Prop := c i = h ∨ ∃ a ∈ l, a.1.1 = i ∧ a.2.1 = h
/-- The owners on a drawn permutation. Checks at used points fail. -/
def mid (pk : Pks M m) (c : Fin m → M.X) (P : Equiv.Perm M.X) (b : Bool) (k : Sec M m × A) : (x : M.Call ⊕ Ask (pool M m) Empty (Raw M m Pk)) →
    State M m Seen → Prog (Z ⊕ G) (Two V RG) (Rep (pool M m) No (Saw M m Seen) x × State M m Seen)
  | .inr (.peek (.inl t)), s => pure (see (if b then some k else none) t, s)
  | .inr (.peek (.inr t)), s => pure (decide (b ∧ ¬ Used c s.1 t.1 t.2.1 ∧ P (t.2.1 + M.inn (k.1 t.1)) + M.out (k.1 t.1) = t.2.2), s)
  | x, s => below nans (blank see) pk P (if b then some k.1 else none) x s
theorem mid_false (pk c P k) : mid see pk c P false k = below nans (blank see) pk P none := by
  funext x s
  rcases x with x | x | x | t | t <;> rfl
abbrev host' (b P k) (x : Keyed.Call (One M) (Sec M m × A) (Raw M m Pk) (Z ⊕ G)) (l) := Keyed.host (RG := Two V RG) ((probes see).at P l) b P k x l
variable [Fintype A] [Nonempty A]
theorem up_host' (b P k l) (u : Prog (Z ⊕ G) (Two V RG) β) : ((u.via up).via lift).serve (host' see b P k) l = (·, l) <$> u := by
  induction u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem same_point (inj : Injective M.inn) (two : 1 < Fintype.card M.Key) {i j : Fin m} {a b : M.X}
    (h : (fun s : Sec M m × A => a + M.inn (s.1 i)) = fun s => b + M.inn (s.1 j)) : i = j ∧ a = b := by
  have x := Classical.arbitrary A
  have ab : a = b := add_right_cancel (congrFun h (fun _ => 0, x))
  refine ⟨by_contra fun n => ?_, ab⟩
  obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card two 0
  have := congrFun h (update (fun _ => 0) i k, x)
  simp only [ab, update_self, update_of_ne (Ne.symm n), add_right_inj] at this
  exact hk (inj this)
theorem mute_iff (inj : Injective M.inn) (two : 1 < Fintype.card M.Key) (y v) (l : Cache M m) (g : Fin m × M.X × M.X) :
    (probes see).mute (widen (firsts e y v ++ l.map logged)) (.inr g) ↔ Used y.1 l g.1 g.2.1 := by
  simp only [probes, widen, firsts, List.map_append, List.mem_append, List.map_ofFn, List.map_map, List.mem_ofFn, List.mem_map, or_and_right, exists_or]
  refine or_congr ⟨?_, fun h => ⟨_, ⟨g.1, rfl⟩, by rw [← h]; rfl⟩⟩ ⟨?_, fun ⟨a, ha, h, h'⟩ => ⟨_, ⟨a, ha, rfl⟩, by rw [← h, ← h']; rfl⟩⟩
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; obtain ⟨rfl, h⟩ := same_point inj two h; exact h
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact ⟨a, ha, same_point inj two h⟩
variable (inj : Injective M.inn) (two : 1 < Fintype.card M.Key)
include inj two
theorem relay_host' (pk) (p : Low M m Seen α) (b : Bool) (P k y v) (s : State M m Seen) :
    (p.serve (fun c s => (relay nans pk c s).via lift) s).serve (host' see b P k) (widen (firsts e y v ++ s.1.map logged)) =
      (fun r => (r, widen (firsts e y v ++ r.2.1.map logged))) <$> p.serve (mid see pk y.1 (P ()) b k) s := by
  rw [serve_serve_pair, show ((s, widen (firsts e y v ++ s.1.map logged)) : State M m Seen × _) =
    (fun s : State M m Seen => (s, widen (firsts e y v ++ s.1.map logged))) s from rfl,
    ← serve_abs (h := mid see pk y.1 (P ()) b k) (fun s : State M m Seen => (s, widen (A := A) (firsts e y v ++ s.1.map logged))) fun x u => ?_]
  · simp only [Functor.map_map]
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x | x
  iterate 3 rfl
  · simp only [relay, below, owner, mid]
    split
    · rfl
    · simp only [via_self, _root_.map_bind, via_bind, serve_seq, up_host', bind_map_left]
      refine congrArg _ (funext fun h => ?_)
      cases b
      · refine congrArg (Prog.draw _) (funext fun y => ?_)
        show Prog.ret _ = Prog.ret _
        simp [logged, widen]
      · show Prog.ret _ = Prog.ret _
        simp [logged, widen, wide, valReq]
  · exact a.elim
  · cases b
    · rfl
    · show Prog.ret _ = Prog.ret _
      simp [Keyed.Probes.at, probes]
  · show Prog.ret _ = Prog.ret _
    congr 3
    cases b
    · simp [Keyed.Probes.at, probes]
    simp only [Keyed.Probes.at, if_true, Option.bind_some, mute_iff see e inj two]
    by_cases w : Used y.1 u.1 x.1 x.2.1
    · simp [w, probes]
    · simp [w, probes, Keyed.entry]
theorem game_eq' (b : Bool) : (probes see).game (unif (Sec M m × A)) b (player' e B) = (do
    let k ← sample (unif (Sec M m × A)); let P ← sample (unif (Unit → Equiv.Perm M.X)); let s ← sample (unif _); let y ← pre s
    let v ← (if b then pure fun i => twist e (y.2 i) (k.1 i) (P () (y.1 i + M.inn (k.1 i))) else sample (unif (Fin m → M.X)) :)
    (fun r => (((r, s, y, v), k, widen (firsts e y v ++ r.2.1.map logged)), P)) <$>
      (B (named e s v)).serve (mid see (named e s v) y.1 (P ()) b k) ([], [])) := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  refine congrArg₂ Prog.draw (by congr; exact Subsingleton.elim _ _) (funext fun P => congrArg (Prog.draw _) (funext fun s => ?_))
  show ((((s, ·) <$> (head e s).via lift) >>= _).serve (host' see b P k) [] >>= _) = pre s >>= _
  simp only [head, via_bind, serve_seq, up_host', bind_map_left, LawfulMonad.bind_assoc, serve_pure, pure_bind]
  refine congrArg _ (funext fun y => ?_)
  have h (v) (l) (hl : l = widen (firsts e y v)) : (((B (named e s v)).serve (fun c u => (relay nans (named e s v) c u).via lift) ([], [])).serve
      (host' see b P k) l >>= fun a => pure (((a.1, s, y, v), k, a.2), P)) = (fun r => (((r, s, y, v), k, widen (firsts e y v ++ r.2.1.map logged)), P)) <$>
      (B (named e s v)).serve (mid see (named e s v) y.1 (P ()) b k) ([], []) := by
    have := relay_host' see e inj two (named e s v) (B (named e s v)) b P k y v ([], [])
    rw [List.map_nil, List.append_nil] at this
    rw [hl, this]
    simp only [bind_pure_comp, Functor.map_map]
  cases b
  · exact congrArg₂ Prog.draw (by congr) (funext fun v => h v _ (by simp [widen, firsts, comp_def]))
  · refine .trans (h _ _ (by simp [widen, firsts, comp_def, wide])) ?_
    simp only [keyReq, wide, add_zero, if_true, pure_bind]
omit inj two [Fintype A] [Nonempty A]
variable {B}
theorem lift_calls {o : _ → Bool} {o' : Keyed.Call (One M) (Sec M m × A) (Raw M m Pk) (Z ⊕ G) → Bool}
    (h : ∀ x, Law.Calls o' (lift (Seen := Seen) x) (o x).toNat) {u : KProg M m (Saw M m Seen) β} {n} (hu : Law.Calls o u n) :
    Law.Calls o' (u.via lift) n := by
  induction u generalizing n with
  | ret => trivial
  | draw w k ih => exact fun b hb => ih b (hu b hb)
  | ask x k ih => exact lawCalls_mono (lawCalls_bind (h x) fun r => ih r (hu.2 r)) (by have := hu.1; omega)
theorem lift_one (x) : Law.Calls Keyed.Call.counted (lift (M := M) (m := m) (A := A) (Seen := Seen) x) (Keyed.Call.counted x).toNat ∧
    Law.Calls Keyed.Call.batch (lift (M := M) (m := m) (A := A) (Seen := Seen) x) (Keyed.Call.batch x).toNat := by
  rcases x with _ | _ | _ | _ | _ <;> exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
theorem player_counted' {j q d h} (c : Played (mark (M := pool M m)) (onP (M := pool M m)) j q d h B) :
    Counted (Keyed.Call.oracle fun _ => true) Keyed.Call.counted j q d h (player' (A := A) e B) := by
  have := played_wide (J := Unit) (host := fun y : Start M m => fun c s => (relay nans (named e y.1 y.2.2) c s).via (lift (A := A))) 1 c
    (fun y => named e y.1 y.2.2) (a' := Keyed.Call.oracle fun _ => true) (o' := Keyed.Call.counted) (n := 0) (n' := 0) (fun _ x s hx => ?_)
    (fun _ x s => (one_mul (onP (M := pool M m) x).toNat).symm ▸ lift_calls (fun x => (lift_one x).1)
      (relay_calls nans _ _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) (fun _ => le_rfl) x s))
    (pre := fun _ => sample (unif _) >>= fun s => (s, ·) <$> (head e s).via lift) (fun _ s _ => lawCalls_map _ (lift_calls (fun x => (lift_one x).1)
      (Modes.calls_seq (up_calls _ (fun _ => rfl) _) le_rfl fun _ => ⟨le_rfl, fun _ => trivial⟩))) (fun _ => ([], []))
    (fin := fun y r => pure (r, y)) fun _ _ => trivial
  · simpa only [Nat.zero_add, one_mul, add_zero, player'] using ((plays ..).2.2.2.2 _ this).1 ()
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x
  · exact ⟨.ask (.side z) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.inv () _) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.fwd () _) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases hx
  · exact ⟨.ask (.test x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
theorem player_batches' {n} (c : ∀ pk, Law.Calls (req (M := pool M m)) (B pk) n) : Law.Calls Keyed.Call.batch (player' (A := A) e B) (n + 1) :=
  Modes.calls_seq (k := 1) (fun s _ => lawCalls_map _ (lift_calls (fun x => (lift_one x).2)
    (Modes.calls_seq (up_calls _ (fun _ => rfl) _) (Nat.zero_le _) fun _ => ⟨le_rfl, fun _ => trivial⟩))) (Nat.le_add_left _ _) fun _ =>
    lawCalls_bind (b := 0) (Modes.calls_serve (fun x s => lift_calls (fun x => (lift_one x).2)
      (relay_calls nans _ _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) (fun _ => le_rfl) x s)) (c _) _) fun _ => trivial
end Vrf.Symmetric.Ideal.Many.Predict
