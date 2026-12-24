import PRFDepth.Constructions.Hybrids
import PRFDepth.Background.Rounds
/-!
# The tree of Goldreich, Goldwasser and Micali

The generator expands each node into `d` children. Its leaves look like a uniform table, by a hybrid over the levels.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Function

section
variable {k d M : ℕ}

/-- The block number `j` of a string, in blocks of `k` bits. -/
def block (k : ℕ) (y : Str M) (j : ℕ) : Str k := fun i => orZero y (i + k * j)

/-- From a seed at the level `j`, follow a path down for `t` steps. -/
def walk (g : Str k → Str M) (path : ℕ → Fin d) (j t : ℕ) (seed : Str k) : Str k :=
  (List.range' j t).foldl (fun s i => block k (g s) (path i)) seed

/-- The node at which a path meets the level `j`. -/
def nodeAt (j : ℕ) (path : ℕ → Fin d) : Fin j → Fin d := fun i => path i

/-- Distinct blocks of uniform strings are uniform. -/
theorem law_blocks {N V : Type} [Finite N] [Finite V] (room : d * k ≤ M) (place : V → N × Fin d)
    (distinct : Injective place) :
    (law fun (table : N → Str M) v => block k (table (place v).1) (place v).2) = unif _ := by
  let position (b : V × Fin k) : N × Fin M := ((place b.1).1, (finProdFinEquiv ((place b.1).2, b.2)).castLE room)
  have injective : Injective position := fun b b' same => by
    obtain ⟨node, bit⟩ := Prod.mk.inj same
    obtain ⟨child, offset⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective room bit))
    exact Prod.ext (distinct (Prod.ext node child)) offset
  rw [← law_equiv (Equiv.curry N (Fin M) F2), ← law_bijective (Equiv.curry V (Fin k) F2).bijective,
    ← law_comp (law_restrict injective) (Equiv.curry V (Fin k) F2)]
  exact law_congr fun table => funext fun v => funext fun i => dite_eq_left (position (v, i)).2.2

/-- A walk of `t` steps takes `t` calls, one after another. -/
theorem inRounds_walk {m : ℕ → ℕ} (path : ℕ → Fin d) (j t : ℕ) (seed : Str k) :
    InRounds t 1 (fun p : Point => p.1 ≤ k) fun f : Oracle m => walk (f.at k) path j t seed := by
  induction t generalizing j seed with
  | zero => exact .const seed
  | succ t ih =>
    exact (InRounds.call (R := fun p : Point => Str (m p.1)) (allowed := (·.1 ≤ k)) ⟨k, seed⟩ le_rfl).bind fun y =>
      ih (j + 1) (block k y (path j))

end

variable {α : Type} {m : ℕ → ℕ} {G : Game m} [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] {e : α → Tree}
  {w : α → G.World} {k p d r j t M : α → ℕ}

@[ptime] theorem ptime_block {y : ∀ a, Str (M a)} (hk : PTime e k) (hy : PTime e y) (hj : PTime e j) :
    PTime e fun a => block (k a) (y a) (j a) := by unfold block; ptime

@[ptime] theorem otime_walk {path : ∀ a, ℕ → Fin (d a)} {seed : ∀ a, Str (k a)} (hk : PTime e k)
    (hm : PTime e fun a => m (k a)) (hpath : PTime (ext e fun _ => ℕ) fun q => path q.1 q.2) (hj : PTime e j) (ht : PTime e t)
    (hseed : PTime e seed) :
    OTime e (fun a => walk ((w a).oracle.at (k a)) (path a) (j a) (t a) (seed a)) fun a => (w a).both := by
  refine otime_foldl (I := fun _ _ => True) (.of_bounded (by ptime)) (by simp) (by ptime) hseed ?_
  exact otime_let (fun q => Str (m (k q.1.1))) (fun ⟨⟨a, s⟩, _⟩ => (w a).oracle.at _ s)
    (fun ⟨⟨a, _⟩, i⟩ y => block (k a) y (path a i)) (by ptime) (PTime.oTime (by ptime))

/-- **The leaves of the tree look like a uniform table** to an adversary with `p` queries. In the hybrid `j`, the seeds at the
level `j` are uniform. The generator's outputs on them are a table of samples, and once those are uniform, so is the
next level. -/
theorem Exploits.tree {X : α → Type} [∀ a, Coded (X a)] (A : ∀ a, List (Str (k a)) → X a × Bool)
    (path : ∀ a, X a → ℕ → Fin (d a)) (room : ∀ a, d a * k a ≤ m (k a))
    (hk : PTime e k) (hm : PTime e fun a => m (k a)) (hp : PTime e p) (hd : PTime e d) (hr : PTime e r)
    (hA : OTime (ext e fun a => List (Str (k a))) (fun q => A q.1 q.2) fun q => (w q.1).both)
    (hpath : PTime (ext (ext e X) fun _ => ℕ) fun q => path q.1.1 q.1.2 q.2) :
    Exploits e (fun a => gap (law fun seed x => walk ((w a).oracle.at (k a)) (path a x) 0 (r a) seed)
      (law fun (leaves : (Fin (r a) → Fin (d a)) → Str (k a)) x => leaves (nodeAt (r a) (path a x)))
      fun F => interact (A a) F (p a) []) w k := by
  let down (a : α) (j : ℕ) (x : X a) := walk ((w a).oracle.at (k a)) (path a x) j (r a - j)
  have level := table (e := ext e fun _ => ℕ) (w := fun q => w q.1) (A := fun q => A q.1) hk.weaken hm.weaken hp.weaken
    (fun q x => nodeAt q.2 (path q.1 x)) (fun q y x => down q.1 (q.2 + 1) x (block _ y (path q.1 x q.2)))
    (by ptime) (by simp only [down]; ptime) (by ptime) (by unfold nodeAt; ptime)
  refine (hybrid (fun a j => (unif ((Fin j → Fin (d a)) → Str (k a))).pr fun seeds =>
      interact (A a) (fun x => down a j x (seeds (nodeAt j (path a x)))) (p a) [] = true)
    level hr fun a j above => ?_).congr fun a => ?_
  · have step (x seed) : down a j x seed = down a (j + 1) x (block _ ((w a).oracle.at _ seed) (path a x j)) := by
      simp only [down, show r a - j = r a - (j + 1) + 1 by omega]
      rfl
    have next := law_blocks (room a) (fun v : Fin (j + 1) → Fin (d a) => (Fin.init v, v (Fin.last j)))
      (LeftInverse.injective (g := fun v => Fin.snoc v.1 v.2) fun v => Fin.snoc_init_self v)
    rw [← pr_unif_comp next]
    simp only [gap, Law.iid, ← law_pi_eq_pi, ← unif_pi, pr_law, step]
    rfl
  · have root (x) : nodeAt 0 (path a x) = Fin.elim0 := Subsingleton.elim ..
    rw [gap, pr_law, pr_law, ← pr_unif_comp (law_apply (K := fun _ : Fin 0 → Fin (d a) => Str (k a)) Fin.elim0)]
    simp only [down, root, Nat.sub_self]
    rfl

end PRFDepth
