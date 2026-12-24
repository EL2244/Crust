import RangeAvoidance.Halving.Reading
import RangeAvoidance.FindRoot

/-!
# Taking the oracle's choices out of the answer (Section 4.2 and Claim 8.15)

To test whether a word is hereditarily compressible, we go down its chain, search for each root label, and check it
with NP questions. If all the labels exist, every search succeeds. If one does not, some check fails, there or earlier.
The place of the failure may depend on the oracle, but the verdict does not.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

namespace Layout.Efficient

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N h j : α → ℕ} {L : ∀ a, Layout (N a)}
  {G : ∀ a, Ω → Str (N a) → Str (L a).B} {τs σs : ∀ a, (L a).Roots} {Y : ∀ a, Ω → Word (L a).B}

/-- The search for the root label of the word number `j` of a sequence succeeds if the rest of the chain compresses. A
single block needs no checksums. -/
theorem search_root (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hj : PTime e j) (hY : Readable e K Y) :
    Finds e K.merlin fun a ω x => j a < (L a).J → ∀ τs, (L a).ChainCompresses (G a ω) (h a) τs →
      IsRoot (G a ω) (h a) (Y a ω) (orZero τs (j a)) → x = orZero τs (j a) := by
  have pred : PTime e fun a => h a - 1 := by ptime
  have le' (a) : h a - 1 ≤ N a := (Nat.sub_le _ _).trans (le a)
  have task : Task.Efficient e (fun a =>
      ⟨N a, (L a).B, h a - 1 + 1, G a, Y a, (L a).scheme _, fun ω => (L a).segment (G a ω) (h a - 1) (j a)⟩) K :=
    ⟨pred.succ, hL.G, hY, hL.scheme pred le',
      (hL.weaken (ι := fun a => Str (N a) × Str (h a - 1 + 1))).segment pred.weaken (fun _ => le' _) hj.weaken
        PTime.var.fst PTime.var.snd⟩
  refine (task.find_root fun a => (L a).room_lt.le).bind (β := fun a => Str (N a)) <|
    (hL.G.weaken.preimage (hY.weaken.on .nil)).map (fun p o => if h p.1 = 0 then o.getD p.2 else p.2) (by ptime) ?_
  rintro ⟨a, x⟩ ω _ rfl found lt τs chain root
  dsimp only at found lt τs chain root ⊢
  split
  · next zero => rw [zero] at root; rw [first_eq_some.2 root]; rfl
  · rw [show h a = h a - 1 + 1 by omega] at root chain
    exact found _ root (chain.exists_candidate (le' a) lt)

/-- The search for all root labels of a derived sequence, one word after another. -/
theorem search_derived (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hτs : PTime e τs) :
    Finds e K.merlin fun a ω σs => (L a).ChainCompresses (G a ω) (h a + 1) (τs a) →
      (L a).Compresses (G a ω) (h a) ((L a).derived (G a ω) (h a) (τs a)) (L a).J σs := by
  have := hL.G.inputs
  have := hL.J
  refine (Finds.loop (fun a ω k σs => (L a).ChainCompresses (G a ω) (h a + 1) (τs a) →
    (L a).Compresses (G a ω) (h a) ((L a).derived (G a ω) (h a) (τs a)) k σs) (by ptime) hL.J hτs ?_).mono
    fun _ _ _ h => h fun _ _ lt => absurd lt (Nat.not_lt_zero _)
  have hL' := (hL.weaken (ι := fun _ => ℕ)).weaken (ι := fun p => (L p.1).Roots)
  refine (hL'.search_root hh.weaken.weaken (fun _ => le _) PTime.var.weaken
    (hL'.derived (τ := fun p => (L p.1.1).previous p.2 p.1.2) hh.weaken.weaken (fun _ => le _) hτs.weaken.weaken
      PTime.var.weaken (by ptime))).map (fun p => (L p.1.1).store p.2 p.1.2) (by ptime) fun p ω x found lt old chain => ?_
  have old := old chain
  obtain ⟨σs, all, rest⟩ := chain
  refine old.store lt ?_
  have root := all _ lt
  rw [← old.previous_eq (all.mono lt.le)] at root
  exact found lt σs rest root ▸ root

/-- The check of all root labels of a derived sequence. -/
theorem check_derived (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hτs : PTime e τs) (hσs : PTime e σs) :
    Decides e K.merlin fun a ω => (L a).Compresses (G a ω) (h a) ((L a).derived (G a ω) (h a) (τs a)) (L a).J (σs a) :=
  .forall_lt (fun a ω l => IsRoot (G a ω) (h a) ((L a).derived (G a ω) (h a) (τs a) l ((L a).previous (σs a) l))
    (orZero (σs a) l)) hL.J <| by
  have := hL.G.inputs
  exact decides_isRoot hL.G.weaken (fun _ => (L _).room_lt.le) hh.weaken
    (hL.weaken.derived hh.weaken (fun _ => le _) hτs.weaken .var (by ptime)) (by ptime)

/-- Whether the whole chain compresses is decided by searching and checking at each height. -/
theorem decides_chain (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hτs : PTime e τs) :
    Decides e K.merlin fun a ω => (L a).ChainCompresses (G a ω) (h a) (τs a) := by
  have := hL.G.inputs
  have := hL.J
  -- The state says whether all checks have passed so far, and holds the latest root labels.
  refine (Finds.loop (x := fun a => (true, τs a)) (fun a ω t s => (L a).ChainCompresses (G a ω) (h a) (τs a) ↔
    s.1 = true ∧ (L a).ChainCompresses (G a ω) (h a - t) s.2) (by ptime) hh (by ptime) ?_).map (fun _ s => s.1) (by ptime)
    fun a ω s iff => by simpa [ChainCompresses] using (iff (by simp)).symm
  have hL' := (hL.weaken (ι := fun _ => ℕ)).weaken (ι := fun p => Bool × (L p.1).Roots)
  have le' (a t) : h a - t ≤ N a := (Nat.sub_le _ _).trans (le a)
  refine (hL'.search_derived (h := fun p => h p.1.1 - (p.1.2 + 1)) (by ptime) (fun _ => le' ..) PTime.var.snd).bind <|
    ((hL'.weaken (ι := fun p => (L p.1.1).Roots)).check_derived (h := fun q => h q.1.1.1 - (q.1.1.2 + 1))
      (τs := fun q => q.1.2.2) (σs := fun q => q.2) (by ptime) (fun _ => le' ..) (by ptime) .var).map
      (fun q b => (decide (q.1.2.1 = true ∧ b = true), q.2)) (by ptime) ?_
  rintro ⟨⟨⟨a, t⟩, ok, ρs⟩, σs⟩ ω b checked found lt old
  dsimp only at checked found lt old ⊢
  rw [old, show h a - t = h a - (t + 1) + 1 by omega, decide_eq_true_iff, checked, and_assoc]
  refine and_congr_right' ⟨fun chain => ⟨found chain, ?_⟩, fun good => ⟨σs, good⟩⟩
  have ⟨_, all, rest⟩ := chain
  exact (found chain).unique all ▸ rest

/-- **Decide (Claim 8.15).** The verdict on a word is computed, and is the same for all answers to the borderline
questions. -/
theorem verdict (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hY : Readable e K Y) :
    Computes e K.merlin fun a ω => (L a).verdict (G a ω) (h a) (Y a ω) := by
  have := hL.J
  refine (hL.search_root hh le (.const 0) hY).bind <|
    (decides_isRoot hL.G.weaken (fun _ => (L _).room_lt.le) hh.weaken hY.weaken .var).bind <|
    (hL.weaken.weaken.decides_chain (τs := fun q _ => q.1.2) hh.weaken.weaken (fun _ => le _) (by ptime)).map
      (fun q b => if q.2 = true ∧ b = true then some q.1.2 else none) (by ptime) ?_
  rintro ⟨⟨a, τ⟩, b⟩ ω b' chain root found
  dsimp only at chain root found ⊢
  split
  · next good => exact (verdict_eq_some.2 ⟨root.1 good.1, chain.1 good.2⟩).symm
  · next bad =>
    refine (first_eq_none.2 fun τ' good => bad ?_).symm
    have zero : orZero (fun _ : Fin (L a).J => τ') 0 = τ' := dite_eq_left (L a).J_pos
    obtain rfl : τ = τ' := (found (L a).J_pos _ good.2 (zero.symm ▸ good.1)).trans zero
    exact ⟨root.2 good.1, chain.2 good.2⟩

end Layout.Efficient

end RangeAvoidance
