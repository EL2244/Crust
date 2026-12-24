import Vrf.Symmetric.Ideal.Statement
import Vrf.Qrom.Keyed
import Vrf.Qrom.Proof.Modes.Counts
import Vrf.Qrom.Counted
import Vrf.Qrom.Statement.Played
/-! # The owner with a cache, on keyed calls and on a drawn permutation -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Classical Common Quantum Vrf.Core Qrom Function
variable {Z G K α β σ Q Q' : Type} {V : Z → Type} {RG : G → Type} {R : Q → Type} {R' : Q' → Type}

theorem played_serve {I : Type} {a o : Q → Bool} {a' o' : Q' → Bool} {host : β → (x : Q) → σ → Prog Q' R' (R x × σ)}
    {p : I → Prog Q R α} {q d h n} (c : Played a o 1 q d h p) (inp : β → I) (pw : ∀ y x s, a x → ∃ g, Reads a' o' g (o x).toNat ∧ host y x s = (·, s) <$> g)
    (u : ∀ y x s, Law.Calls o' (host y x s) (o x).toNat) {pre : Prog Q' R' β} (hp : Law.Calls o' pre n) (st : β → σ) :
    Counted a' o' 1 q d (n + h) (pre >>= fun y => (·, y) <$> (p (inp y)).serve (host y) (st y)) := by
  obtain ⟨B, m, e⟩ := c
  have pw' (y) : ∀ x s, a x → ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host y x s = (·, s) <$> g := fun x s hx => by
    obtain ⟨g, hg, eg⟩ := pw y x s hx
    exact ⟨g, by cases ho : o x <;> simpa [ho] using hg, eg⟩
  have key (y : β) {t : Tree B.S Q R α} {q d h} (ht : t.Caps o (Reads a o · 1) q d h) (s : σ) :
      (t.serve (host y) (fun a s => .ret ((a, s), y)) s).Caps o' (Reads a' o' · 1) q d h := by
    induction t generalizing q d h s with
    | ret a => trivial
    | draw p k ih => exact fun b hb => ih b (ht b hb) s
    | ask x k ih =>
      exact caps_after.2 (Law.spends_of_calls (u y x s) ht.1 fun r m hm =>
        (ih r.1 (ht.2 _) r.2).mono (fun _ u => u) le_rfl le_rfl hm)
    | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
    | layer l f k ih => exact ⟨fun x => (Reads.served (pw' y) (ht.1 x)).2 s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
  refine counted_tree (t := after pre fun y => (B.tree (inp y)).serve (host y) (fun a s => .ret ((a, s), y)) (st y)) m.1
    (caps_after.2 (Law.spends_of_calls hp (Nat.le_add_right _ _) fun y k hk =>
      (key y (m.2 _) _).mono (fun _ u => u) le_rfl le_rfl (by omega))) fun τ g t => ?_
  rw [shadow_after, ← bind_eq, lawWith_seq, lawWith_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [← (shadow_serve _ (m.2 _) (fun f v => (Reads.served (pw' y.1) v).1) _ _).lawWith_eq, ← bind_eq, lawWith_map,
    lawWith_seq, lawWith_serve, lawWith_serve, e _]
  rfl
theorem counted_serve {a o : Q → Bool} {a' o' : Q' → Bool} {host : β → (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {q d h n}
    (c : Counted a o 1 q d h p) (pw : ∀ y x s, a x → ∃ g, Reads a' o' g (o x).toNat ∧ host y x s = (·, s) <$> g)
    (u : ∀ y x s, Law.Calls o' (host y x s) (o x).toNat) {pre : Prog Q' R' β} (hp : Law.Calls o' pre n) (st : β → σ) :
    Counted a' o' 1 q d (n + h) (pre >>= fun y => (·, y) <$> p.serve (host y) (st y)) :=
  let ⟨B, m, e⟩ := c; played_serve (p := fun _ : Unit => p) ⟨B, m, fun _ => e⟩ (fun _ => ()) pw u hp st

variable (M : Mode V RG K) {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}
abbrev Ask (Act Peek : Type) := Asks M.In Act Peek
abbrev Rep (Ans : Act → Type) (Seen : Peek → Type) : M.Call ⊕ Ask M Act Peek → Type := Two M.Ans (Asks.Reply M.X Ans Seen)
/-- Requested inputs with their points and values, and the log of requests. -/
abbrev St (Ans : Act → Type) (Seen : Peek → Type) :=
  List (M.In × M.X × M.X) × List ((c : Ask M Act Peek) × Asks.Reply M.X Ans Seen c)
variable (ans : (a : Act) → Ans a) (pk : M.S × M.R) (pt : M.In → Z)
def owner (side : (z : Z ⊕ G) → Prog Q R (Two V RG z)) (perm : Bool × M.X → Prog Q R M.X) (fresh : M.In → M.X → Prog Q R M.X)
    (test : (p : Peek) → Prog Q R (Seen p)) : (c : M.Call ⊕ Ask M Act Peek) → St M Ans Seen → Prog Q R (Rep M Ans Seen c × St M Ans Seen)
  | .inl (.inl z), s => (·, s) <$> side z
  | .inl (.inr x), s => (·, s) <$> perm x
  | .inr (.output x), s => match s.1.find? (·.1 = x) with
    | some e => pure (some e.2.2, s.1, ⟨.output x, some e.2.2⟩ :: s.2)
    | none => do
      let h ← (M.hash (pt x)).via side; let y ← fresh x h
      pure (some y, s.1 ++ [(x, h, y)], ⟨.output x, some y⟩ :: s.2)
  | .inr (.act a), s => pure (ans a, s.1, ⟨.act a, ans a⟩ :: s.2)
  | .inr (.peek p), s => (·, s) <$> test p
abbrev One (M : Mode V RG K) : Unit → Type := fun _ => M.X
abbrev KCall (Peek : Type) := Keyed.Call (One M) M.Key Peek (Z ⊕ G)
abbrev KProg (Seen : Peek → Type) := Prog (KCall M Peek) (Keyed.Call.Reply Seen (Two V RG))
def ask1 (z lam : M.Key → M.X) : KProg M Seen M.X := .ask (.keyed 1 fun _ => { key := (), z, lam }) fun y => .ret (y 0)
def up (z : Z ⊕ G) : KProg M Seen (Two V RG z) := .ask (.side z) .ret
/-- The adversary is shown P − y. -/
def relay (y : M.X) := owner (Seen := Seen) M ans (M.inputAt pk) (up M)
  (fun | (true, a) => .ask (.fwd () a) fun b => .ret (b - y) | (false, b) => .ask (.inv () (b + y)) .ret)
  (fun _ h => ask1 M (fun k => h + M.inn k) fun k => M.out k - y) fun p => .ask (.test p) .ret
def coin : Prog Q R M.X := .draw (unif (Fin 1 → M.X)) fun y => .ret (y 0)
variable (see : Option M.Key → (p : Peek) → Seen p)
/-- The owner on a drawn permutation, with the key or with uniform values. -/
def below (P : Equiv.Perm M.X) (ok : Option M.Key) := owner M ans pt (R := Two V RG) call (fun x => pure (both P x))
  (fun _ h => ok.elim (coin M) fun k => pure (P (h + M.inn k) + M.out k)) fun p => pure (see ok p)
def shift (P : Equiv.Perm M.X) (y : M.X) : Equiv.Perm M.X := P.trans (.subRight y)
variable (p : Prog _ (Rep M Ans Seen) α)
def head : KProg M Seen (M.X × (M.Key → M.X) × M.X) := do
  let c ← (M.hash (M.seedAt pk.1)).via (up M); let b ← (M.target pk).via (up M)
  pure (c, b, ← ask1 M (fun k => c + M.inn k) fun k => - b k)
/-- The relay keeps y in its state. -/
def relay' (c : M.Call ⊕ Ask M Act Peek) (s : M.X × St M Ans Seen) : KProg M Seen (Rep M Ans Seen c × M.X × St M Ans Seen) :=
  (fun r => (r.1, s.1, r.2)) <$> relay M ans pk s.1 c s.2
def player : KProg M Seen ((α × M.X × St M Ans Seen) × M.X × (M.Key → M.X) × M.X) :=
  head M pk >>= fun y => (·, y) <$> p.serve (relay' M ans pk) (y.2.2, [], [])
def logged (y : M.X) (e : M.In × M.X × M.X) : (c : Keyed.Req (One M) M.Key) × One M c.key :=
  ⟨{ key := (), z k := e.2.1 + M.inn k, lam k := M.out k - y }, e.2.2⟩
def first (y : M.X × (M.Key → M.X) × M.X) : (c : Keyed.Req (One M) M.Key) × One M c.key :=
  ⟨{ key := (), z k := y.1 + M.inn k, lam k := - y.2.1 k }, y.2.2⟩

theorem up_host (b P k l) (u : Prog (Z ⊕ G) (Two V RG) β) :
    (u.via (up M)).serve (Keyed.host see b P k) l = (·, l) <$> u := by
  induction u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem relay_host (b : Bool) (P k y f) (s : St M Ans Seen) :
    (p.serve (relay' M ans pk) (y, s)).serve (Keyed.host see b P k) (f :: s.1.map (logged M y)) =
      (fun r => ((r.1, y, r.2), f :: r.2.1.map (logged M y))) <$>
        p.serve (below M ans (M.inputAt pk) see (shift M (P ()) y) (if b then some k else none)) s := by
  rw [serve_serve_pair, show (((y, s), f :: s.1.map (logged M y)) : (M.X × St M Ans Seen) × Keyed.Log (One M) M.Key) =
    (fun s : St M Ans Seen => ((y, s), f :: s.1.map (logged M y))) s from rfl,
    ← serve_abs (h := below M ans (M.inputAt pk) see (shift M (P ()) y) (if b then some k else none))
      (fun s : St M Ans Seen => ((y, s), f :: s.1.map (logged M y))) fun x e => ?_]
  · simp only [Functor.map_map]
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x
  iterate 3 rfl
  · simp only [relay', relay, below, owner]
    split
    · rfl
    · simp only [via_self, _root_.map_bind, serve_seq, up_host, bind_map_left]
      refine congrArg _ (funext fun h => ?_)
      cases b
      · refine congrArg (Prog.draw _) (funext fun y => ?_)
        show Prog.ret _ = Prog.ret _
        simp [logged]
      · show Prog.ret _ = Prog.ret _
        simp [logged, shift, add_sub_assoc, sub_add_eq_add_sub]
  · rfl
  · rfl
/-- The game of keyed calls around the player. -/
theorem game_eq (b : Bool) : Keyed.game (unif M.Key) see b (player M ans pk p) = (do
    let k ← sample (unif M.Key); let P ← sample (unif (Unit → Equiv.Perm M.X))
    let c ← M.hash (M.seedAt pk.1); let t ← M.target pk
    let y ← (if b then pure (P () (c + M.inn k) - t k) else coin M :)
    (fun r => (((r.1, y, r.2), c, t, y), k, first M (c, t, y) :: r.2.1.map (logged M y))) <$>
      p.serve (below M ans (M.inputAt pk) see (shift M (P ()) y) (if b then some k else none)) ([], [])) := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  refine congrArg₂ Prog.draw (by congr; exact Subsingleton.elim _ _) (funext fun P => ?_)
  show _ >>= _ = _ >>= _
  simp only [player, head, serve_seq, up_host, bind_map_left, LawfulMonad.bind_assoc, Common.serve_map]
  refine congrArg _ (funext fun c => congrArg _ (funext fun t => ?_))
  have e (y) (l) (hl : l = [first M (c, t, y)]) : ((p.serve (relay' M ans pk) (y, [], [])).serve (Keyed.host see b P k) l >>= fun a =>
      pure ((a.1, c, t, y), k, a.2)) = (fun r => (((r.1, y, r.2), c, t, y), k, first M (c, t, y) :: r.2.1.map (logged M y))) <$>
      p.serve (below M ans (M.inputAt pk) see (shift M (P ()) y) (if b then some k else none)) ([], []) := by
    rw [hl]; erw [relay_host M ans pk see p b P k y (first M (c, t, y)) ([], [])]
    simp only [bind_map_left, bind_pure_comp, Functor.map_map]
  cases b
  · exact congrArg (Prog.draw _) (funext fun y => e (y 0) _ (by simp [first]))
  · rw [sub_eq_add_neg]; exact e _ _ (by simp [first])
end Vrf.Symmetric.Ideal
