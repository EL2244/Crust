import Vrf.Hash.Proof.Each
import Vrf.Hash.OneInput.Statement.Ideal
import Vrf.Hash.Proof.Schemes
/-! The algorithms from one monad to another, and at a fixed hash. -/
noncomputable section
namespace Vrf.Hash
open Classical Common
variable {α β : Type}
namespace Sim
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] (S : Sim M M')
theorem findSome {f : α → M (Option β)} {f' : α → M' (Option β)} (h : ∀ a, S.rel (f a) (f' a)) (l : List α) :
    S.rel (l.findSomeM? f) (l.findSomeM? f') := by
  induction l with
  | nil => exact S.pure _
  | cons a l ih => exact S.bind (h a) fun | some _ => S.pure _ | none => ih
theorem option [LawfulMonad M] [LawfulMonad M'] {f : α → M β} {f' : α → M' β} (h : ∀ a, S.rel (f a) (f' a)) :
    ∀ o : Option α, S.rel (o.mapM f) (o.mapM f')
  | none => S.pure _
  | some a => S.map _ (h a)
end Sim
theorem mapM_id (f : α → β) (o : Option α) : o.mapM (m := Id) f = o.map f := by cases o <;> rfl
theorem findSome_id (f : α → Option β) (l : List α) : l.findSomeM? (m := Id) f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.findSome?_cons, ← ih]; rfl
theorem find_cons {P : Type} (f : α → Log P (Option β)) (a : α) (l : List α) :
    ((a :: l).findSomeM? f).2 = (f a).2 ++ if (f a).1 = none then (l.findSomeM? f).2 else [] := by
  rw [List.findSomeM?_cons, Log.bind_snd]; cases (f a).1 <;> rfl
theorem mem_find {P : Type} {f : α → Log P (Option β)} {l : List α} {x} (h : x ∈ (l.findSomeM? f).2) : ∃ a, x ∈ (f a).2 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [find_cons, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, h⟩
    · split at h
      exacts [ih h, nomatch h]

namespace OneInput
variable {Msg : Type} (s : Shape Msg)
section
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_choose {r : Fin s.tries → M Node} {r' : Fin s.tries → M' Node} (h : ∀ t, S.rel (r t) (r' t)) (m) :
    S.rel (choose s r m) (choose s r' m) := S.bind (S.findSome (fun t => S.bind (h t) fun _ => S.pure _) _) fun _ => S.pure _
variable {H : s.Pt → M Node} {H' : s.Pt → M' Node} (h : ∀ x, S.rel (H x) (H' x))
include h
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_pick (pk c r m) : S.rel (pick s H pk c r m) (pick s H' pk c r m) := sim_choose s S (fun _ => h _) m
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_run (t c i a b x) : S.rel (run s H t c i a b x) (run s H' t c i a b x) := S.walk (fun _ _ => h _) ..
theorem sim_rand (k) : S.rel (rand s H k) (rand s H' k) := S.map _ (h _)
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_values (t c k d) : S.rel (values s H t c k d) (values s H' t c k d) :=
  S.each fun _ => S.bind (h _) fun _ => sim_run s S h ..
theorem sim_leaf (seed t c) : S.rel (leaf s H seed t c) (leaf s H' seed t c) :=
  S.bind (h _) fun _ => S.bind (sim_rand s S h _) fun _ => S.bind (sim_values s S h ..) fun _ => h _
theorem sim_key (seed t) : S.rel (key s H seed t) (key s H' seed t) :=
  S.map _ (S.node (fun _ _ _ _ => h _) (fun _ => sim_leaf s S h ..) ..)
theorem sim_opening (seed pk c m) : S.rel (opening s H seed pk c m) (opening s H' seed pk c m) :=
  S.bind (h _) fun _ => S.bind (sim_rand s S h _) fun _ => S.bind (sim_pick s S h ..) <|
    S.option fun _ => S.bind (sim_values s S h ..) fun _ => S.pure _
theorem sim_eval (seed pk c m) : S.rel (eval s H seed pk c m) (eval s H' seed pk c m) :=
  S.bind (sim_opening s S h ..) (S.option fun _ => h _)
theorem sim_prove (seed pk c m) : S.rel (prove s H seed pk c m) (prove s H' seed pk c m) :=
  S.bind (sim_opening s S h ..) <| S.option fun _ =>
    S.bind (S.siblings (fun _ _ _ _ => h _) (fun _ => sim_leaf s S h ..) ..) fun _ => S.pure _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_root (t c d π) : S.rel (root s H t c d π) (root s H' t c d π) :=
  S.bind (S.each fun _ => sim_run s S h ..) fun _ => S.bind (h _) fun _ => S.climb (fun _ _ _ _ => h _) ..
theorem sim_verify (pk c m π) : S.rel (verify s H pk c m π) (verify s H' pk c m π) :=
  S.ite (S.bind (sim_pick s S h ..) fun
    | none => S.pure _
    | some _ => S.bind (sim_root s S h ..) fun _ => S.ite (S.map _ (h _)) (S.pure _)) (S.pure _)
end

/-! ## At a fixed hash -/
/-- The test of one digest. -/
def test (t : Fin s.tries) (y : Node) : Option (ℕ × s.Digits) :=
  if s.Valid (s.read (cut 16 y)) then some (t.1, s.read (cut 16 y)) else none
abbrev chooseI (row : Fin s.tries → Node) (m : Msg) : Option (ℕ × s.Digits) := choose s (M := Id) row m
theorem choose_eq (row : Fin s.tries → Node) (m) : chooseI s row m =
    ((List.finRange s.tries).findSome? fun t => test s t (row t)).or ((s.given m).map (0, ·)) := by
  rw [← findSome_id]; rfl
theorem choose_none {row : Fin s.tries → Node} {m} :
    chooseI s row m = none ↔ (∀ t, ¬ s.Valid (s.read (cut 16 (row t)))) ∧ s.given m = none := by
  simp [choose_eq, test]
variable {s}
theorem choose_some {row : Fin s.tries → Node} {m z} (h : chooseI s row m = some z) :
    (∃ t : Fin s.tries, z = (t.1, s.read (cut 16 (row t))) ∧ s.Valid z.2) ∨ (z.1 = 0 ∧ s.given m = some z.2) := by
  rw [choose_eq, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨t, -, h⟩ := List.exists_of_findSome?_eq_some h
    unfold test at h; split at h <;> cases h
    exact .inl ⟨t, rfl, ‹_›⟩
  · obtain ⟨d, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inr ⟨rfl, a⟩
theorem choose_valid (ok : s.Ok) {row : Fin s.tries → Node} {m z} (h : chooseI s row m = some z) : s.Valid z.2 := by
  rcases choose_some h with ⟨_, _, v⟩ | ⟨_, a⟩
  · exact v
  · rcases ok.kind with k | k
    · simp [k.2.2] at a
    · obtain ⟨d, b, v⟩ := k.2.2 m; rw [Option.mem_def, a, Option.some_inj] at b; exact b ▸ v
variable (s) (g : s.Pt → Node)
abbrev runI (t : Half) (c i a b : ℕ) (x : Node) : Node := run s (M := Id) g t c i a b x
theorem run_self (t c i a x) : runI s g t c i a a x = x := by rw [runI, run, Nat.sub_self]; rfl
theorem run_succ (t c i x) {a b : ℕ} (h : a ≤ b) :
    runI s g t c i a (b + 1) x = g (.step t (ix (32 * c + i)) (.ofNat _ b) (runI s g t c i a b x)) := by
  have := walkI_add (fun k x => g (.step t (ix (32 * c + i)) (.ofNat _ (b + 1 - 1 - k)) x)) 1 (b - a) x
  rw [show 1 + (b - a) = b + 1 - a by omega] at this
  refine this.trans ?_
  simp only [show ∀ k, b + 1 - 1 - (1 + k) = b - 1 - k from fun k => by omega]; rfl
theorem run_run (t c i x) {a b e : ℕ} (h : a ≤ b) (k : b ≤ e) : runI s g t c i b e (runI s g t c i a b x) = runI s g t c i a e x := by
  induction e, k using Nat.le_induction with
  | base => exact run_self ..
  | succ e k ih => rw [run_succ _ _ _ _ _ _ k, ih, run_succ _ _ _ _ _ _ (h.trans k)]
/-- The secrets of a slot: its seed, its randomiser and value j of chain i. -/
def seedI (seed : Node) (c : ℕ) : Node := g (.slot seed (ix c))
def randI (seed : Node) (c : ℕ) : Str s.n := cut s.n (g (.rand (seedI s g seed c))) s.short
def chainI (seed : Node) (t : Half) (c i j : ℕ) : Node := runI s g t c i 0 j (g (.start (seedI s g seed c) (ix i)))
abbrev pickI (pk : Key) (c : ℕ) (r : Str s.n) (m : Msg) : Option (ℕ × s.Digits) := pick s (M := Id) g pk c r m
abbrev leafI (seed : Node) (t : Half) (c : ℕ) : Node := leaf s (M := Id) g seed t c
abbrev parI : ℕ → ℕ → Node → Node → Node := par s (M := Id) g
abbrev keyI (seed : Node) (t : Half) : Key := key s (M := Id) g seed t
abbrev outI (pk : Key) (c t : ℕ) (r : Str s.n) (y : Fin s.v → Node) (m : Msg) : Node := output s (M := Id) g pk c t r y m
abbrev evalI (seed : Node) (pk : Key) (c : ℕ) (m : Msg) : Option Node := eval s (M := Id) g seed pk c m
abbrev proveI (seed : Node) (pk : Key) (c : ℕ) (m : Msg) : Option s.Proof := prove s (M := Id) g seed pk c m
abbrev rootI (t : Half) (c : ℕ) (d : s.Digits) (π : s.Proof) : Node := root s (M := Id) g t c d π
abbrev verifyI (pk : Key) (c : ℕ) (m : Msg) (π : s.Proof) : Option Node := verify s (M := Id) g pk c m π
theorem leaf_eq (seed t c) : leafI s g seed t c = g (.leaf t (ix c) (randI s g seed c) fun i => chainI s g seed t c i s.top) :=
  congrArg (fun y => g (.leaf t (ix c) (randI s g seed c) y)) (each_id _)
theorem key_eq (seed t) : keyI s g seed t = Fin.append t (nodeI (parI s g) (leafI s g seed t) s.h 0) := rfl
theorem opening_eq (seed) (pk : Key) (c m) : opening s (M := Id) g seed pk c m = (pickI s g pk c (randI s g seed c) m).map fun z =>
    (z.1, randI s g seed c, fun i : Fin s.v => chainI s g seed pk.salt c i (z.2 i)) :=
  (mapM_id _ _).trans (congrArg (Option.map · _) (funext fun z => congrArg (fun y => (z.1, randI s g seed c, y)) (each_id _)))
theorem eval_eq (seed) (pk : Key) (c m) : evalI s g seed pk c m = (pickI s g pk c (randI s g seed c) m).map fun z =>
    outI s g pk c z.1 (randI s g seed c) (fun i : Fin s.v => chainI s g seed pk.salt c i (z.2 i)) m :=
  (mapM_id _ _).trans (by rw [opening_eq, Option.map_map]; rfl)
theorem prove_eq (seed) (pk : Key) (c m) : proveI s g seed pk c m = (pickI s g pk c (randI s g seed c) m).map fun z =>
    (randI s g seed c, fun i : Fin s.v => chainI s g seed pk.salt c i (z.2 i), siblingsI (parI s g) (leafI s g seed pk.salt) s.h c) :=
  (mapM_id _ _).trans (by rw [opening_eq, Option.map_map]; rfl)
theorem root_eq (t c d π) : rootI s g t c d π =
    climbI (parI s g) 0 c (g (.leaf t (ix c) π.1 fun i => runI s g t c i (d i) s.top (π.2.1 i))) π.2.2 :=
  congrArg (fun y => climbI (parI s g) 0 c (g (.leaf t (ix c) π.1 y)) π.2.2) (each_id _)
theorem verify_eq (pk c m π) : verifyI s g pk c m π = if π.2.2.length = s.h then (pickI s g pk c π.1 m).bind fun z =>
    if rootI s g pk.salt c z.2 π = pk.root then some (outI s g pk c z.1 π.1 π.2.1 m) else none else none := by
  unfold verifyI verify
  split
  · show Option.elim (pickI s g pk c π.1 m) _ _ = _
    cases pickI s g pk c π.1 m <;> rfl
  · rfl
theorem verify_some {pk c m π y} : verifyI s g pk c m π = some y ↔ π.2.2.length = s.h ∧ ∃ z, pickI s g pk c π.1 m = some z ∧
    rootI s g pk.salt c z.2 π = pk.root ∧ y = outI s g pk c z.1 π.1 π.2.1 m := by
  simp only [verify_eq, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some_inj, eq_comm (a := y)]
theorem key_salt (seed t) : (keyI s g seed t).salt = t := Table.salt_append ..
theorem key_root (seed t) : (keyI s g seed t).root = nodeI (parI s g) (leafI s g seed t) s.h 0 := Table.root_append ..
theorem verify_prove (seed t) (c : s.Slot) (m p) (h : proveI s g seed (keyI s g seed t) c m = some p) :
    p.2.2.length = s.h ∧ verifyI s g (keyI s g seed t) c m p = evalI s g seed (keyI s g seed t) c m := by
  rw [prove_eq, Option.map_eq_some_iff] at h
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨siblingsI_length .., ?_⟩
  rw [eval_eq, hz, Option.map_some, verify_some]
  refine ⟨siblingsI_length .., z, hz, ?_, rfl⟩
  rw [root_eq, key_root, key_salt, ← climbI_siblings _ _ c.2, leaf_eq]
  simp only [chainI, run_run s g _ _ _ _ (Nat.zero_le _) (Nat.le_of_lt_succ (z.2 _).2)]
end OneInput
end Vrf.Hash
