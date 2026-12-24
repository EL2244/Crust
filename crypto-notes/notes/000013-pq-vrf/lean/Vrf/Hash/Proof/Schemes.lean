import Vrf.Hash.Proof.Paths
import Common.Oracle
/-! The chain tree and the Merkle table: passage between monads, honest proofs, and two openings. -/
namespace Vrf.Hash
open Common
variable {P Z N α β Msg : Type}

theorem fixed_bind {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  show fixed g (p.bind f) = _
  induction p with
  | ret a => simp [Prog.bind, fixed]
  | draw p k ih => simp [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask x k ih => simp [Prog.bind, fixed, ih]
/-- At a fixed oracle a program has the value of the plain function. -/
def Sim.fixed {V : Z → Type} (g : (z : Z) → V z) : Sim (Prog Z V) Id where
  rel p a := Common.fixed g p = .pure a
  pure _ := rfl
  bind := fun {_ _ _ a _ _} h k => by rw [fixed_bind, h, PMF.pure_bind]; exact k a

namespace ChainTree
section
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
  {H : Point Node Node Msg → M Node} {H' : Point Node Node Msg → M' Node} (h : ∀ x, S.rel (H x) (H' x)) (s : Shape)
include h
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_down (j x) : S.rel (down H j x) (down H' j x) := S.walk (fun _ _ => h _) ..
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_secret (seed c j) : S.rel (secret H s seed c j) (secret H' s seed c j) := S.bind (h _) (sim_down S h _)
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_key (seed) : S.rel (key H s seed) (key H' s seed) :=
  S.node (fun _ _ _ _ => h _) (fun _ => sim_secret S h ..) ..
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_eval (seed pk p m) : S.rel (eval H s seed pk p m) (eval H' s seed pk p m) :=
  S.bind (sim_secret S h ..) fun _ => h _
theorem sim_prove (seed p) : S.rel (prove H s seed p) (prove H' s seed p) :=
  S.bind (sim_secret S h ..) fun _ =>
    S.bind (S.siblings (fun _ _ _ _ => h _) (fun _ => sim_secret S h ..) ..) fun _ => S.pure _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_root (p π) : S.rel (root H s p π) (root H' s p π) :=
  S.bind (sim_down S h ..) fun _ => S.climb (fun _ _ _ _ => h _) ..
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_opens (pk p π) : S.rel (opens H s pk p π) (opens H' s pk p π) := S.ite (S.bind (sim_root S h ..) fun _ => S.pure _) (S.pure _)
theorem sim_verify (pk p m π) : S.rel (verify H s pk p m π) (verify H' s pk p m π) :=
  S.bind (sim_opens S h ..) fun _ => S.ite (S.map _ (h _)) (S.pure _)
end
variable (g : Point Node Node Msg → Node) (s : Shape)
theorem down_eq (j x) : down (M := Id) g j x = (fun x => g (.step x))^[j] x := walkI_const ..
theorem secret_eq (seed c j) :
    secret (M := Id) g s seed c j = (fun x => g (.step x))^[s.L - j] (g (.secret seed (ix c))) := down_eq ..
theorem down_secret (seed c) {j k : ℕ} (hj : j + k ≤ s.L) :
    down (M := Id) g k (secret (M := Id) g s seed c (j + k)) = secret (M := Id) g s seed c j := by
  rw [down_eq, secret_eq, secret_eq, ← Function.iterate_add_apply, show k + (s.L - (j + k)) = s.L - j by omega]
theorem opens_iff (pk p π) : opens (M := Id) g s pk p π = true ↔ π.2.length = s.h ∧ root (M := Id) g s p π = pk := by
  unfold opens; split
  · next e => exact decide_eq_true_iff.trans (and_iff_right e).symm
  · next e => exact ⟨nofun, fun a => (e a.1).elim⟩
theorem verify_eq (pk p m π) : verify (M := Id) g s pk p m π =
    if (opens (M := Id) g s pk p π).run = true then some (output (M := Id) g s pk p π.1 m) else none := rfl
theorem root_prove (seed) (p : s.Pos) : root (M := Id) g s p (prove (M := Id) g s seed p) = key (M := Id) g s seed := by
  have := down_secret g s seed p.1 (j := 0) (k := p.2 + 1) (by have := p.2.2; omega)
  rw [Nat.zero_add] at this
  show climbI (par (M := Id) g) 0 p.1 (down (M := Id) g _ (secret (M := Id) g s seed p.1 (p.2 + 1))) (siblingsI ..) = _
  rw [this]; exact climbI_siblings _ (secret (M := Id) g s seed · 0) p.1.2
theorem opens_prove (seed) (p : s.Pos) :
    opens (M := Id) g s (key (M := Id) g s seed) p (prove (M := Id) g s seed p) = true :=
  (opens_iff ..).2 ⟨siblingsI_length .., root_prove ..⟩
theorem verify_prove (seed) (p : s.Pos) (m) : verify (M := Id) g s (key (M := Id) g s seed) p m (prove (M := Id) g s seed p)
    = some (eval (M := Id) g s seed (key (M := Id) g s seed) p m) := by rw [verify_eq]; exact if_pos (opens_prove ..)
theorem root_noted (p π) : (root (noted g) s p π).1 = root (M := Id) g s p π :=
  sim_root (Sim.value _) (fun _ => rfl) s p π
theorem meet_root [DecidableEq Msg] (p : s.Pos) {π π' : Proof} (h : π.2.length = π'.2.length) :
    Meet g (root (noted g) s p π) (root (noted g) s p π') (π = π') :=
  (Meet.bind (Meet.walk (pt := fun _ x => Point.step x) (fun _ _ _ e => by cases e; rfl) ..)
    (Meet.climb (pt := fun _ _ l r => Point.parent l r) (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) _ _ _ _ h)).mono
    fun e => Prod.ext e.1 e.2
end ChainTree

namespace Table
section
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
  {H : Point Key Half Msg → M Node} {H' : Point Key Half Msg → M' Node} (k : ∀ x, S.rel (H x) (H' x)) (h : ℕ)
include k
theorem sim_secret (seed c) : S.rel (secret H seed c) (secret H' seed c) := S.map _ (k _)
theorem sim_leaf (seed t c) : S.rel (leaf H seed t c) (leaf H' seed t c) := S.bind (sim_secret S k ..) fun _ => k _
theorem sim_key (seed) : S.rel (key H h seed) (key H' h seed) :=
  S.bind (k _) fun _ => S.bind (S.node (fun _ _ _ _ => k _) (fun _ => sim_leaf S k ..) ..) fun _ => S.pure _
theorem sim_eval (seed pk c m) : S.rel (eval H h seed pk c m) (eval H' h seed pk c m) :=
  S.bind (sim_secret S k ..) fun _ => k _
theorem sim_prove (seed pk c) : S.rel (prove H h seed pk c) (prove H' h seed pk c) :=
  S.bind (sim_secret S k ..) fun _ =>
    S.bind (S.siblings (fun _ _ _ _ => k _) (fun _ => sim_leaf S k ..) ..) fun _ => S.pure _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_root (pk c π) : S.rel (root H h pk c π) (root H' h pk c π) :=
  S.bind (k _) fun _ => S.climb (fun _ _ _ _ => k _) ..
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_opens (pk c π) : S.rel (opens H h pk c π) (opens H' h pk c π) := S.ite (S.bind (sim_root S k ..) fun _ => S.pure _) (S.pure _)
theorem sim_verify (pk c m π) : S.rel (verify H h pk c m π) (verify H' h pk c m π) :=
  S.bind (sim_opens S k ..) fun _ => S.ite (S.map _ (k _)) (S.pure _)
end
variable (g : Point Key Half Msg → Node) (h : ℕ)
theorem salt_append (t : Half) (r : Node) : Key.salt (Fin.append t r) = t :=
  funext fun i => Fin.append_left t r i
theorem root_append (t : Half) (r : Node) : Key.root (Fin.append t r) = r := funext fun i => Fin.append_right t r i
theorem opens_iff (pk c π) : opens (M := Id) g h pk c π = true ↔ π.2.length = h ∧ root (M := Id) g h pk c π = pk.root := by
  unfold opens; split
  · next e => exact decide_eq_true_iff.trans (and_iff_right e).symm
  · next e => exact ⟨nofun, fun a => (e a.1).elim⟩
theorem verify_eq (pk c m π) : verify (M := Id) g h pk c m π =
    if (opens (M := Id) g h pk c π).run = true then some (output (M := Id) g h pk c π.1 m) else none := rfl
theorem key_root (seed) : (key (M := Id) g h seed).root =
    nodeI (par (M := Id) g) (leaf (M := Id) g seed (key (M := Id) g h seed).salt) h 0 := by
  have : key (M := Id) g h seed = Fin.append (cut 16 (g (.salt seed)))
    (nodeI (par (M := Id) g) (leaf (M := Id) g seed (cut 16 (g (.salt seed)))) h 0) := rfl
  rw [this, salt_append, root_append]
theorem opens_prove (seed) (c : Fin (2 ^ h)) : opens (M := Id) g h (key (M := Id) g h seed) c
    (prove (M := Id) g h seed (key (M := Id) g h seed) c) = true :=
  (opens_iff ..).2 ⟨siblingsI_length .., by rw [key_root]; exact climbI_siblings _ (leaf (M := Id) g seed _) c.2⟩
theorem verify_prove (seed) (c : Fin (2 ^ h)) (m) : verify (M := Id) g h (key (M := Id) g h seed) c m
    (prove (M := Id) g h seed (key (M := Id) g h seed) c) = some (eval (M := Id) g h seed (key (M := Id) g h seed) c m) := by
  rw [verify_eq]; exact if_pos (opens_prove ..)
theorem root_noted (pk c π) : (root (noted g) h pk c π).1 = root (M := Id) g h pk c π :=
  sim_root (Sim.value _) (fun _ => rfl) h pk c π
theorem meet_root [DecidableEq Msg] (pk c) {π π' : Proof} (e : π.2.length = π'.2.length) :
    Meet g (root (noted g) h pk c π) (root (noted g) h pk c π') (π = π') :=
  (Meet.bind (Meet.noted _ _)
    (Meet.climb (pt := fun _ _ l r => Point.parent l r) (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) _ _ _ _ e)).mono
    fun e => Prod.ext (by injection e.1) e.2
end Table
end Vrf.Hash
