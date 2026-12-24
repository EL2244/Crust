import Vrf.Symmetric.ManyIdeal.Statement
import Vrf.Symmetric.Ideal.Proof.Games
/-! # Many owners on keyed calls. All public keys come from one batch, whose answers are turned into strings. -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many
open Classical Common Vrf.Core Qrom Function Vole
open scoped ENNReal
variable {Z G K α β : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) (m : ℕ)

/-- The mode whose inputs name an owner. Only its types are used. -/
@[reducible] def pool : Mode V RG K := { M with In := Fin m × M.In, inputAt pk e := M.inputAt pk e.2 }
abbrev Pks := Fin m → M.S × M.R
abbrev Sec := Fin m → M.Key
/-- The hashed seeds, and the targets of all strings. -/
abbrev Pre := (Fin m → M.X) × (Fin m → M.R → M.Key → M.X)
abbrev KProg {Peek : Type} (Seen : Peek → Type) := Prog (Keyed.Call (One M) (Sec M m) Peek (Z ⊕ G)) (Keyed.Call.Reply Seen (Two V RG))
variable {M m} {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type} (ans : (a : Act) → Ans a)
  (see : Option (Sec M m) → (p : Peek) → Seen p) (e : M.R ≃ M.X)
def pts (pk : Pks M m) (x : Fin m × M.In) : Z := M.inputAt (pk x.1) x.2
def pre (s : Fin m → M.S) : Prog (Z ⊕ G) (Two V RG) (Pre M m) := do
  pure (← each m fun i => M.hash (M.seedAt (s i)), ← each m fun i => Vole.all fun r => M.target (s i, r))
def twist (T : M.R → M.Key → M.X) (k : M.Key) : Equiv.Perm M.X :=
  if h : Bijective (T · k) then (Equiv.ofBijective _ h).symm.trans e else 1
theorem twist_eq {T : M.R → M.Key → M.X} {k} (h : Bijective (T · k)) : twist e T k = (Equiv.ofBijective _ h).symm.trans e := dif_pos h
def keyReq (y : Pre M m) (i : Fin m) : Keyed.Req (One M) (Sec M m) :=
  { key := (), z k := y.1 i + M.inn (k i), lam _ := 0, turn k := twist e (y.2 i) (k i) }
def valReq (x : Fin m × M.In) (h : M.X) : Keyed.Req (One M) (Sec M m) := { key := (), z k := h + M.inn (k x.1), lam k := M.out (k x.1) }
def up (z : Z ⊕ G) : KProg M m Seen (Two V RG z) := .ask (.side z) .ret
def relay (pk : Pks M m) := owner (Seen := Seen) (pool M m) ans (pts pk) (up (M := M) (m := m))
  (fun | (true, a) => .ask (.fwd () a) .ret | (false, b) => .ask (.inv () b) .ret)
  (fun x h => .ask (.keyed 1 fun _ => valReq x h) fun y => .ret (y 0)) fun p => .ask (.test p) .ret
/-- The owners on a drawn permutation, with the keys or with uniform values. -/
def below (pk : Pks M m) (P : Equiv.Perm M.X) (ok : Option (Sec M m)) := owner (pool M m) ans (pts pk) (R := Two V RG) call
  (fun x => pure (both P x)) (fun x h => ok.elim (coin M) fun k => pure (P (h + M.inn (k x.1)) + M.out (k x.1))) fun p => pure (see ok p)
theorem below_none (pk : Pks M m) (P) : below ans see pk P none = Ideal.below (pool M m) ans (pts pk) (fun _ => see none) P none := rfl
def named (s : Fin m → M.S) (y : Fin m → M.X) : Pks M m := fun i => (s i, e.symm (y i))
def head (s : Fin m → M.S) : KProg M m Seen (Pre M m × (Fin m → M.X)) := do
  let y ← (pre s).via up
  .ask (.keyed m (keyReq e y)) fun v => .ret (y, v)
variable (B : Pks M m → Prog _ (Rep (pool M m) Ans Seen) α)
def player (s : Fin m → M.S) : KProg M m Seen ((α × St (pool M m) Ans Seen) × Pre M m × (Fin m → M.X)) :=
  head e s >>= fun y => (·, y) <$> (B (named e s y.2)).serve (relay ans (named e s y.2)) ([], [])
def logged (x : (Fin m × M.In) × M.X × M.X) : (c : Keyed.Req (One M) (Sec M m)) × One M c.key := ⟨valReq x.1 x.2.1, x.2.2⟩
def firsts (y : Pre M m) (v : Fin m → M.X) : Keyed.Log (One M) (Sec M m) := List.ofFn fun i => ⟨keyReq e y i, v i⟩

theorem up_host (b P k l) (u : Prog (Z ⊕ G) (Two V RG) β) : (u.via up).serve (Keyed.host see b P k) l = (·, l) <$> u := by
  induction u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem relay_host (pk) (p : Prog _ (Rep (pool M m) Ans Seen) α) (b : Bool) (P k f) (s : St (pool M m) Ans Seen) :
    (p.serve (relay ans pk) s).serve (Keyed.host see b P k) (f ++ s.1.map logged) =
      (fun r => (r, f ++ r.2.1.map logged)) <$> p.serve (below ans see pk (P ()) (if b then some k else none)) s := by
  rw [serve_serve_pair, show ((s, f ++ s.1.map logged) : St (pool M m) Ans Seen × Keyed.Log (One M) (Sec M m)) =
    (fun s : St (pool M m) Ans Seen => (s, f ++ s.1.map logged)) s from rfl,
    ← serve_abs (h := below ans see pk (P ()) (if b then some k else none))
      (fun s : St (pool M m) Ans Seen => (s, f ++ s.1.map logged)) fun x e => ?_]
  · simp only [Functor.map_map]
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x
  iterate 3 rfl
  · simp only [relay, below, owner]
    split
    · rfl
    · simp only [via_self, _root_.map_bind, serve_seq, up_host, bind_map_left]
      refine congrArg _ (funext fun h => ?_)
      cases b
      · refine congrArg (Prog.draw _) (funext fun y => ?_)
        show Prog.ret _ = Prog.ret _
        simp [logged]
      · show Prog.ret _ = Prog.ret _
        simp [logged, valReq]
  · rfl
  · rfl
/-- The game of keyed calls around the player. -/
theorem game_eq (s) (b : Bool) : Keyed.game (unif (Sec M m)) see b (player ans e B s) = (do
    let k ← sample (unif (Sec M m)); let P ← sample (unif (Unit → Equiv.Perm M.X)); let y ← pre s
    let v ← (if b then pure fun i => twist e (y.2 i) (k i) (P () (y.1 i + M.inn (k i))) else sample (unif (Fin m → M.X)) :)
    (fun r => ((r, y, v), k, firsts e y v ++ r.2.1.map logged)) <$>
      (B (named e s v)).serve (below ans see (named e s v) (P ()) (if b then some k else none)) ([], [])) := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  refine congrArg₂ Prog.draw (by congr; exact Subsingleton.elim _ _) (funext fun P => ?_)
  show _ >>= _ = _ >>= _
  simp only [player, head, serve_seq, up_host, bind_map_left, LawfulMonad.bind_assoc, Common.serve_map]
  refine congrArg _ (funext fun y => ?_)
  have h (v) (l) (hl : l = firsts e y v) : (((B (named e s v)).serve (relay ans (named e s v)) ([], [])).serve (Keyed.host see b P k) l >>= fun a =>
      pure ((a.1, y, v), k, a.2)) = (fun r => ((r, y, v), k, firsts e y v ++ r.2.1.map logged)) <$>
      (B (named e s v)).serve (below ans see (named e s v) (P ()) (if b then some k else none)) ([], []) := by
    have := relay_host ans see (named e s v) (B (named e s v)) b P k (firsts e y v) ([], [])
    rw [List.map_nil, List.append_nil] at this
    rw [hl, this]
    simp only [bind_map_left, bind_pure_comp, Functor.map_map]
  cases b
  · exact congrArg₂ Prog.draw (by congr) (funext fun v => h v _ rfl)
  · refine .trans (h _ _ rfl) ?_
    simp only [keyReq, add_zero, if_true, pure_bind]

/-! ## Counts -/
theorem up_calls (c : Keyed.Call (One M) (Sec M m) Peek (Z ⊕ G) → Bool) (hc : ∀ x, c (.side x) = false) (p : Prog (Z ⊕ G) (Two V RG) β) :
    Law.Calls c (p.via (up (Seen := Seen))) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [hc], fun r => Modes.calls_le (ih r) (Nat.zero_le _)⟩
theorem relay_calls (pk) (c : Keyed.Call (One M) (Sec M m) Peek (Z ⊕ G) → Bool) (hc : ∀ x, c (.side x) = false)
    (o : M.Call ⊕ Ask (pool M m) Act Peek → Bool)
    (h₁ : ∀ b x u v, (c (.fwd u v)).toNat ≤ (o (.inl (.inr (b, x)))).toNat ∧ (c (.inv u v)).toNat ≤ (o (.inl (.inr (b, x)))).toNat)
    (h₂ : ∀ x n r, (c (.keyed n r)).toNat ≤ (o (.inr (.output x))).toNat) (h₃ : ∀ x, (c (.test x)).toNat ≤ (o (.inr (.peek x))).toNat)
    (x s) : Law.Calls c (relay (Seen := Seen) ans pk x s) (o x).toNat := by
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x
  · exact ⟨by simp [hc], fun _ => trivial⟩
  · exact ⟨(h₁ ..).2, fun _ => trivial⟩
  · exact ⟨(h₁ ..).1, fun _ => trivial⟩
  · simp only [relay, owner]
    split
    · trivial
    · exact Modes.calls_seq (up_calls c hc _) (Nat.zero_le _) fun _ => ⟨h₂ .., fun _ => trivial⟩
  · trivial
  · exact ⟨h₃ _, fun _ => trivial⟩
variable {B} {q d h n : ℕ}
theorem player_counted (c : Played (mark (M := pool M m)) (onP (M := pool M m)) 1 q d h B) (s) :
    Counted (Keyed.Call.oracle fun _ => true) Keyed.Call.counted 1 q d h (player ans e B s) := by
  have := played_serve (host := fun y => relay ans (named e s y.2)) c (fun y : Pre M m × _ => named e s y.2)
    (a' := Keyed.Call.oracle fun _ => true) (o' := Keyed.Call.counted) (fun _ x s hx => ?_)
    (fun _ => relay_calls ans _ _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) fun _ => le_rfl)
    (pre := head e s) (n := 0) (Modes.calls_seq (up_calls _ (fun _ => rfl) _) le_rfl fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => ([], [])
  · rwa [Nat.zero_add] at this
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x
  · exact ⟨up z, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.inv () _) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.fwd () _) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases hx
  · exact ⟨.ask (.test x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
theorem player_batches (c : ∀ pk, Law.Calls (req (M := pool M m)) (B pk) n) (s) : Law.Calls Keyed.Call.batch (player ans e B s) (n + 1) :=
  Modes.calls_seq (k := 1) (Modes.calls_seq (up_calls _ (fun _ => rfl) _) (Nat.zero_le _) fun _ => ⟨le_rfl, fun _ => trivial⟩)
    (Nat.le_add_left _ _) fun _ => Law.calls_map.2 (Modes.calls_serve
    (relay_calls ans _ _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) fun _ => le_rfl) (c _) _)
end Vrf.Symmetric.Ideal.Many
