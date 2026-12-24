import Vrf.Transparency.Witness.Toy
/-! # Small runs for rotatable permutations and for pointers -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Toy Merkle

namespace Agreement.Small
/-- The alternating VRF on the toy cipher. A public key is named by its parity and its key. -/
abbrev L := Alternating.labelling (S := Unit) F8.E
def pub (p : Bool × F8) : Alternating.Pub Unit F8 := ⟨p.1, (), p.2, 0, 1, 0⟩
def T : Tree (Bool × F8) F8 Bool (Free (Bool × F8) F8 Bool) := free F8.bits
abbrev Rn := Run F8 F8 (Alternating.Pub Unit F8) (Bool × F8) Bool (Free (Bool × F8) F8 Bool) (F8 × F8)
/-- Epoch 0 holds the input 1 under an even key, and epoch 1 has an odd key. -/
def run (rows : Option (List (F8 × F8))) (leaves : List (F8 × Bool)) : Rn :=
  let pk : ℕ → Bool × F8 := fun i => if i = 0 then (false, 1) else (true, 3)
  let l : ℕ → List (F8 × Bool) := fun i => if i = 0 then [(3, true)] else leaves
  ⟨pk, l, fun i => T.root (pk i) (l i), fun _ => rows,
    [(.direct (pub (pk 0)) [(1, 3)], 1, 1), (.direct (pub (pk 1)) [(1, 1)], 3, 3), (.rotate (pub (pk 0)) (pub (pk 1)) [(3, 1)], 1, 3)],
    1, 0, 1, (pk 0, T.path 3 T.bits (l 0)), (pk 1, T.path 1 T.bits (l 1))⟩
theorem proofs (rows leaves) : ∀ x ∈ (run rows leaves).proofs, L.rel x.1 x.2 := by
  simp only [run, List.forall_mem_cons, Labelling.rel, Alternating.labelling, label, pub]
  exact ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨0, rfl, rfl⟩, by decide +kernel⟩, nofun⟩
theorem looks (rows) {leaves} (nd : (leaves.map (·.1)).Nodup) : let o := run rows leaves
    Looks pub T (o.proofs.map (·.1)) (o.root 0) 1 o.a ∧ Looks pub T (o.proofs.map (·.1)) (o.root 1) 1 o.a' ∧
      o.a.2.leaf = some true ∧ o.a'.2.leaf = find leaves 1 :=
  have h := Merkle.complete _ _ _ _ T (false, 1) [(3, true)] 3 free_apart (by simp)
  have h' := Merkle.complete _ _ _ _ T (true, 3) leaves 1 free_apart nd
  ⟨⟨⟨_, .head _, List.mem_singleton.2 (congrArg _ h.2.1)⟩, h.1⟩, ⟨⟨_, .tail _ (.head _), List.mem_singleton.2 (congrArg _ h'.2.1)⟩, h'.1⟩,
    h.2.2.trans (by simp [find]), h'.2.2⟩
theorem distinct (rows) {leaves} (nd : (leaves.map (·.1)).Nodup) (i) : (((run rows leaves).leaves i).map (·.1)).Nodup := by
  simp only [run]; split <;> simp [nd]
/-- An honest rotation passes, and both lookups show the entry. -/
theorem honest : let o := run (some [(3, 1)]) [(1, true)]
    (∀ x ∈ o.proofs, L.rel x.1 x.2) ∧ o.Passes pub T (o.proofs.map (·.1)) ∧ o.a.2.leaf = some true ∧ o.a'.2.leaf = some true := by
  have l := looks (some [(3, 1)]) (leaves := [(1, true)]) (by simp)
  refine ⟨proofs _ _, ⟨⟨fun i _ => distinct _ (by simp) i, fun _ _ => rfl, fun _ _ => nofun, fun i h rows e => ?_⟩, zero_le_one, l.1, l.2.1⟩,
    l.2.2.1, l.2.2.2.trans (by simp [find])⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.1 h
  obtain rfl := Option.some.inj e
  refine ⟨⟨?_, ?_, ?_⟩, fun r m => ⟨_, .tail _ (.tail _ (.head _)), m⟩⟩ <;> simp only [find_eq] <;> decide +kernel
/-- If the key may change with no rotation, the entry is lost though the tree keeps its leaves and no two keys open one public key. -/
theorem key_changed : let o := run none [(3, true)]
    (∀ x ∈ o.proofs, L.rel x.1 x.2) ∧ o.leaves 0 ⊆ o.leaves 1 ∧ Looks pub T (o.proofs.map (·.1)) (o.root 0) 1 o.a ∧
      Looks pub T (o.proofs.map (·.1)) (o.root 1) 1 o.a' ∧ ¬ o.Agrees ∧ ∀ b, ¬ Holds L pub T b := by
  have l := looks none (leaves := [(3, true)]) (by simp)
  refine ⟨proofs _ _, List.Subset.refl _, l.1, l.2.1, fun h => ?_, ?_⟩
  · have := l.2.2.2.symm.trans (h.1 true l.2.2.1)
    rw [find_eq] at this; revert this; decide +kernel
  · rintro (b | b)
    · exact fun h => h.1 (F8.E_key _ _ _ (h.2.1.trans h.2.2.symm))
    · exact free_safe _ b
/-- With a hash that is constant, the game on one root is won. -/
theorem game_won (E) : Twice.forks (G := Empty) (R := fun _ => Unit) L pub (⟨fun _ => (), (), F8.bits⟩ : Tree _ F8 Bool Unit) (sent _) E
    (pure ⟨[(.direct (pub (false, 1)) [(1, 3)], 1, 1)], (), 1, ((false, 1), ⟨3, some true, [], none⟩), ((false, 1), ⟨3, none, [], none⟩)⟩) = 1 :=
  wins_one E ⟨fun x m => proofs none [] x (List.mem_singleton.1 m ▸ .head _), ⟨⟨_, .head _, .head _⟩, zero_le, nofun, rfl⟩,
    ⟨⟨_, .head _, .head _⟩, zero_le, fun _ => nofun, rfl⟩, nofun⟩
end Agreement.Small

namespace Pointers.Small
/-- A record is its own input, and the pointer of version `i` with salt `s` is the element `s`. -/
def H : Hash Unit Unit F8 Bool F8 (Unit × F8 × Unit × ℕ × Bool) := ⟨id, (·.2.1)⟩
def T : Tree Unit F8 (Unit × F8 × Unit × ℕ × Bool) (Free Unit F8 (Unit × F8 × Unit × ℕ × Bool)) := free F8.bits
def fork (l l' : List (F8 × Unit × F8 × Unit × ℕ × Bool)) (a a' : List (F8 × Bool)) : 
    Fork Unit Unit F8 Bool F8 (Unit × F8 × Unit × ℕ × Bool) (Free Unit F8 (Unit × F8 × Unit × ℕ × Bool)) :=
  ⟨(), l, l', (), ⟨(), a, [0, 1, 2].map (T.path · T.bits l)⟩, ⟨(), a', [0, 1, 2].map (T.path · T.bits l')⟩⟩
theorem look {l} (nd : (l.map (·.1)).Nodup) {y v} (h : y ∈ [0, 1, 2] ∧ (l.find? (·.1 = y)).map (·.2) = v) :
    T.Shows (T.root () l) () ([0, 1, 2].map (T.path · T.bits l)) y v := h.2 ▸ find_eq l y ▸ shows free_apart () nd h.1
theorem safe (b) : ¬ Holds H T b := by
  rcases b with b | b
  · exact fun h => h.1 h.2
  · exact free_safe _ b
/-- A name with one record and then two: the lookups pass, and the second extends the first. -/
theorem honest : let o := fork [(0, (), 1, (), 0, true)] [(0, (), 1, (), 0, true), (1, (), 2, (), 1, false)] [(1, true)] [(1, true), (2, false)]
    o.Passes H T 0 0 ∧ o.a.chain ≠ o.a'.chain :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨look (by decide +kernel) (by decide +kernel), look (by decide +kernel) (by decide +kernel)⟩,
    look (by decide +kernel) (by decide +kernel), look (by decide +kernel) (by decide +kernel), look (by decide +kernel) (by decide +kernel)⟩,
    by decide +kernel⟩
/-- From two first labels in one tree the clients get different records with no break, so the first label must be unique. -/
theorem two_labels : let l := [(0, (), 2, (), 0, true), (1, (), 2, (), 0, false)]
    (fork l l [(2, true)] [(2, false)]).Passes H T 0 1 ∧ ¬ (fork l l [(2, true)] [(2, false)]).Agrees ∧ ∀ b, ¬ Holds H T b :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨look (by decide +kernel) (by decide +kernel), look (by decide +kernel) (by decide +kernel)⟩,
    look (by decide +kernel) (by decide +kernel), look (by decide +kernel) (by decide +kernel)⟩, fun h => absurd (h.2 rfl) (by decide +kernel), safe⟩
/-- So the game is won against a verifier that accepts each proof as its own output. -/
theorem game_won (E : Env Empty fun _ => Unit) : let l := [(0, (), 2, (), 0, true), (1, (), 2, (), 0, false)]
    forks ⟨Unit, Unit, F8, F8, fun _ _ π => pure (some π)⟩ E id H T (pure (fork l l [(2, true)] [(2, false)], (0 : F8), (1 : F8))) = 1 :=
  pr_one E ⟨_, rfl, _, rfl, two_labels.1, two_labels.2.1⟩
end Pointers.Small
end Vrf.Transparency
