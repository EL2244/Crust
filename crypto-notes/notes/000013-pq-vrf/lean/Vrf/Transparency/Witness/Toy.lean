import Vrf.Transparency.Main.Histories
import Vrf.Transparency.Main.Trees
/-! # Small objects for the witnesses: the field of eight elements, a tree without breaks, and proofs that send the witness -/
noncomputable section
namespace Vrf.Transparency.Toy
open Classical Common Vrf.Nizk

/-! ## The field -/
structure F8 where (v : Fin 8) deriving DecidableEq, Fintype
namespace F8
/-- A numeral names the element with these bits. -/
instance (n : ℕ) : OfNat F8 n := ⟨⟨Fin.ofNat 8 n⟩⟩
def exp (i : ℕ) : F8 := [1, 2, 4, 3, 6, 7, 5].getD (i % 7) 0
def log (a : F8) : ℕ := [0, 0, 1, 3, 2, 6, 4, 5].getD a.v 0
instance : Add F8 := ⟨fun a b => ⟨a.v ^^^ b.v⟩⟩
instance : Neg F8 := ⟨id⟩
instance : Mul F8 := ⟨fun a b => if a = 0 ∨ b = 0 then 0 else exp (log a + log b)⟩
instance : Inv F8 := ⟨fun a => if a = 0 then 0 else exp (7 - log a)⟩
instance : Zero F8 := ⟨⟨0⟩⟩
instance : One F8 := ⟨⟨1⟩⟩
instance : Field F8 := .ofMinimalAxioms F8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨0, 1, by decide⟩
theorem two : ∀ a : F8, a + a = 0 := by decide +kernel
instance : CharP F8 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by
  rw [Nat.cast_succ, Nat.cast_one]; exact two 1)
/-- `E k x = ωx + k`, with `ω` the element of number 2. One value fixes the key. -/
def E (k : F8) : Equiv.Perm F8 :=
  ⟨fun x => ⟨2⟩ * x + k, fun y => ⟨5⟩ * (y + k), by revert k; decide +kernel, by revert k; decide +kernel⟩
theorem E_key : ∀ h k k' : F8, E k h = E k' h → k = k' := by decide +kernel
def bits : List (F8 → Bool) := [(·.v.val.testBit 2), (·.v.val.testBit 1), (·.v.val.testBit 0)]
end F8

/-! ## A tree whose hash is one to one -/
inductive Free (Pk Y D : Type) | zero | wrap (d : D) | leaf (y : Y) (w : Free Pk Y D) | node (a b : Free Pk Y D) | root (pk : Pk) (h : Free Pk Y D)
def free {Pk Y D : Type} (bits : List (Y → Bool)) : Merkle.Tree Pk Y D (Free Pk Y D) where
  hash | .wrap d => .wrap d | .leaf y w => .leaf y w | .node a b => .node a b | .root p h => .root p h
  zero := .zero
  bits := bits
theorem free_safe {Pk Y D : Type} (bits : List (Y → Bool)) (b) : ¬ (free (Pk := Pk) (D := D) bits).Holds b := by
  rcases b with ⟨a, b⟩ | a
  · rintro ⟨n, e⟩; cases a <;> cases b <;> simp_all [free]
  · cases a <;> simp [Merkle.Tree.Holds, free]
theorem free_apart {Pk D : Type} : (free (Pk := Pk) (D := D) F8.bits).Apart := by
  have : ∀ y y' : F8, (F8.bits.all fun b => b y == b y') → y = y' := by decide +kernel
  exact fun y y' h => this y y' (List.all_eq_true.2 fun b m => by simp [h b m])
/-- The bits of labels of any length tell them apart. -/
theorem apart_bits (n : ℕ) {Pk D N : Type} (h : Merkle.Point Pk (Fin n → Bool) D N → N) (z : N) :
    Merkle.Tree.Apart ⟨h, z, List.ofFn fun i y => y i⟩ := fun _ _ e => funext fun i => e _ (List.mem_ofFn.2 ⟨i, rfl⟩)
/-- The true paths for a list of labels show what the tree holds. -/
theorem shows {Pk Y D N : Type} {T : Merkle.Tree Pk Y D N} (ap : T.Apart) (pk : Pk) {l : List (Y × D)} (nd : (l.map (·.1)).Nodup)
    {ys : List Y} {y : Y} (m : y ∈ ys) : T.Shows (T.root pk l) pk (ys.map (T.path · T.bits l)) y (Merkle.find l y) :=
  ⟨_, List.mem_map_of_mem m, Merkle.complete _ _ _ _ T pk l y ap nd⟩
theorem find_eq {Y D : Type} [DecidableEq Y] (l : List (Y × D)) (y : Y) : Merkle.find l y = (l.find? (·.1 = y)).map (·.2) := by
  unfold Merkle.find; congr!
/-- The empty value must count as a break: with a leaf that hashes to it, one root shows an entry and a vacancy, and no two of
the listed points clash. -/
theorem zero_needed : ∃ (T : Merkle.Tree Unit Unit Unit ℕ) (root : ℕ) (π π' : Merkle.Path Unit Unit ℕ), T.Apart ∧ T.Accepts root () π ∧
    T.Accepts root () π' ∧ π.leaf ≠ π'.leaf ∧ ∀ a ∈ T.points () π, ∀ b ∈ T.points () π', ¬ T.Holds (.clash a b) :=
  ⟨⟨fun | .root .. => 1 | _ => 0, 0, []⟩, 1, ⟨(), some (), [], none⟩, ⟨(), none, [], none⟩, fun _ _ _ => rfl,
    ⟨le_rfl, nofun, rfl⟩, ⟨le_rfl, fun _ => nofun, rfl⟩, nofun, by
      simp [Merkle.Tree.points, Merkle.Tree.climb, Merkle.Tree.bottom, Merkle.Tree.Holds]⟩

/-! ## Proofs that send the witness -/
variable {G S W α : Type} {RG : G → Type}
def sent (rel : S → W → Prop) : System rel (fun _ : Empty => Unit) W Unit where
  prove _ w := pure (some w)
  verify s w := pure (decide (rel s w))
  once := False
  σ := Unit
  start := ()
  set _ _ := none
  simulate _ u := pure (none, u)
  secret _ := ()
  guess _ _ := []
  extract _ _ w := some w
variable {rel : S → W → Prop}
theorem sent_lawful : (sent rel).Lawful 0 0 0 0 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ => le_rfl, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
theorem sent_simExt (E : Env (G ⊕ Empty) (Two RG fun _ => Unit)) (X : Trier RG _ S W W Unit α) : (sent rel).simExt E X = 0 := by
  refine pr_zero E (leaves_map_iff.2 (leaves_serve (Inv := fun t : (sent rel).State => ¬ t.failed) (fun c t h => ?_) X id))
  cases c with
  | other g => exact fun _ => h
  | hash z => exact z.elim
  | simulate s => exact h
  | check s π => exact fun f => f.elim h fun n => n.2 ⟨π, rfl, of_decide_eq_true n.1.1⟩
  | guesses => exact h
theorem sent_extracts (ν) : (sent rel).Extracts ν fun _ _ _ => 0 := fun _ _ _ _ X _ _ _ _ => (sent_simExt _ X).le
/-- A pin of the game: a server whose proofs hold and whose output wins on every path wins with chance 1. -/
theorem wins_one (E : Env (G ⊕ Empty) (Two RG fun _ => Unit)) {B : World RG (fun _ => Unit) α} {l : α → List (S × W)} {win : α → Prop}
    (h : Leaves (fun a => (∀ x ∈ l a, rel x.1 x.2) ∧ win a) B) : wins (sent rel) E B l win = 1 := by
  refine pr_one E (Hop.leaves_bind h fun a ⟨r, w⟩ => Hop.leaves_bind (P := fun ok => ∀ v ∈ ok, v = true) ?_ fun _ ok => ⟨ok, w⟩)
  generalize l a = l at r
  induction l with
  | nil => exact nofun
  | cons x l ih =>
    rw [System.verdicts_cons]
    exact leaves_map_iff.2 (leaves_mono (ih fun y m => r y (.tail _ m)) fun _ h =>
      List.forall_mem_cons.2 ⟨decide_eq_true (r x (.head _)), h⟩)
/-- And it never wins if no output does. -/
theorem wins_zero {Z P K : Type} {V : Z → Type} (Γ : System rel V P K) (E : Env (G ⊕ Z) (Two RG V)) {B : World RG V α}
    {l : α → List (S × P)} {win : α → Prop} (h : Leaves (fun a => ¬ win a) B) : wins Γ E B l win = 0 :=
  pr_zero E (Hop.leaves_bind h fun _ n => Hop.leaves_bind (Hop.leaves_true _) fun _ _ w => n w.2)
end Vrf.Transparency.Toy
