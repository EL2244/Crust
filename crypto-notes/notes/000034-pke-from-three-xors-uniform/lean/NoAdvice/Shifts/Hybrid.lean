import NoAdvice.Shifts.OnePart

/-! # The revealed tables look uniform

This is the long hybrid argument, the second half of Proposition 19.6. The parts are replaced by uniform tables in the
order of their ranks. To replace one of them, the reduction draws all the keys that it does not own. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Whole Shift.Maps Fast
fold_notions
seal UPoly Routed.Print.datum

variable {α : Type} [HasInput α] {e : α → Unif.Tree}

/-- Tables of three kinds look uniform together if those of each kind are replaceable. -/
theorem secure_of_three_kinds {X Ω I J K : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Finite (Ω a)]
    [∀ a, Nonempty (Ω a)] [∀ a, Coded (I a)] [∀ a, Coded (J a)] [∀ a, Coded (K a)] [∀ a, Fintype (I a ⊕ J a ⊕ K a)]
    {T : ∀ a, Ω a → I a ⊕ J a ⊕ K a → Table (X a)} {V : ∀ a, I a ⊕ J a ⊕ K a → Keys.Sub (X a)}
    {rk : ∀ a, I a ⊕ J a ⊕ K a → ℕ}
    (first : Replaceable (ext e I) (fun p => T p.1) (fun p => V p.1) (fun p => rk p.1) fun p => .inl p.2)
    (second : Replaceable (ext e J) (fun p => T p.1) (fun p => V p.1) (fun p => rk p.1) fun p => .inr (.inl p.2))
    (third : Replaceable (ext e K) (fun p => T p.1) (fun p => V p.1) (fun p => rk p.1) fun p => .inr (.inr p.2))
    (hrk : PTime e rk) (hV : Coins (ext e fun a => I a ⊕ J a ⊕ K a) fun p => V p.1 p.2) :
    Secure e (fun a => law (T a)) fun a => law fun (u : ∀ i, V a i) i => (u i : Table (X a)) :=
  secure_of_replaceable (.sum first (.sum second third)) hrk hV

variable {S : α → Whole} [∀ a, (S a).toSetting.IsCoded]
  [∀ a s, ((S a).τ.fall s).IsCoded] [∀ a, Coded (S a).Pb] {ρ : α → Routes} {μ : ∀ a, Shift.Maps (S a) 0 1}
  [∀ a, MapsCoded (μ a)] (h : UMaps e ρ μ) (hides : MapsHide e μ)
include h hides

section
variable {f : ∀ a, (S a).Fixed} (hf : PTime e fun a => ((f a).c, (f a).y, (f a).W, (f a).v))
include hf

variable (e ρ μ f) in
/-- The part i looks uniform beside the parts of at least its rank. -/
abbrev PartReplaceable (i : ∀ a, (S a).Part) : Prop :=
  Replaceable e (fun a (k : (μ a).Keys) => parts (ρ a) k (f a)) (fun a => (S a).partSpace)
    (fun a => partRank (S a) (f a).c) i

theorem replaceable_entry {y : ∀ a, (S a).Entry} (hy : PTime e y) : PartReplaceable e ρ μ f fun a => .inl (y a) := by
  have drawn := h.weaken (ι := fun a => (μ a).Keys)
  have hidden := secure_unit (entry_hidden (f := fun p => f p.1) drawn hides.weaken hf.weaken .var hy.weaken)
  have time := drawn.allParts (f := fun p => f p.1) .var hf.weaken
  exact replaceable_block (T := fun a (k : (μ a).Keys) => parts (ρ a) k (f a)) (V := fun a => (S a).partSpace)
    (fun a => isPart_replace ((S a).ownEntry (y a))) (fun a (_ : Unit) => .inl (y a)) (fun _ _ _ _ => rfl) (fun _ => ())
    (fun a k c i other => parts_after_entry (ρ a) k (f a) (y a) c i (other ())) hidden h.whole.engine.points h.keys
    h.whole.partCoins (h.whole.partRank hf.fst) (.pi_const fun _ => hy.inl) (.const ()) time

theorem replaceable_sharing {x : ∀ a, (S a).In × (S a).Ty} {l : α → Option (Fin 3)} (hx : PTime e x) (hl : PTime e l) :
    PartReplaceable e ρ μ f fun a => .inr (.inl (x a, l a)) := by
  have drawn := h.weaken (ι := fun a => (μ a).Keys)
  have hidden := sharing_hidden (f := fun p => f p.1) drawn hides.weaken hf.weaken .var hx.weaken
  have products := drawn.products (f := fun p => f p.1) .var hf.weaken
  have time := (drawn.weaken (ι := fun p => (S p.1).Tgs (x p.1).1.1 → (S p.1).Out (x p.1).1.1 → Fin 2 → (S p.1).Tb))
    |>.partWith (f := fun q => f q.1.1) (x := fun q => Function.update (q.1.2.products (f q.1.1)) (x q.1.1) q.2)
      PTime.var.weaken hf.weaken.weaken (.update products.weaken hx.weaken.weaken .var)
  exact replaceable_beside (T := fun a (k : (μ a).Keys) => parts (ρ a) k (f a)) (V := fun a => (S a).partSpace)
    (fun a => isPart_replace ((S a).ownShare (x a))) (fun a l => .inr (.inl (x a, l)))
    (fun _ _ _ eq => by simpa using eq) l (fun a k c => Keys.products (replace k ((S a).ownShare (x a)) c) (f a) (x a))
    (U := fun a (ω : SharingCoins ((μ a).maps (x a).1 (x a).2)) => selected ((μ a).maps (x a).1 (x a).2)
      (fun y => (S a).side (f a).c y.1.2) (fun o => (ω o).1) fun o ν => (ω o).2 ν)
    (fun a k y => partWith (ρ a) k (f a) (Function.update (k.products (f a)) (x a) y))
    (fun a k => parts_after_sharing (ρ a) k (f a) (x a) (l a)) hidden h.whole.engine.points h.keys h.whole.partCoins
    (h.whole.partRank hf.fst) (.pi_const fun l => (hx.pair (.const l)).inl.inr) hl time

theorem replaceable_lanes {l : ∀ a, (S a).lanes.Shown} (hl : PTime e l) :
    PartReplaceable e ρ μ f fun a => .inr (.inr (l a)) := by
  have drawn := h.weaken (ι := fun a => (μ a).Keys)
  have hidden := lanes_hidden (f := fun p => f p.1) drawn hides.weaken hf.weaken .var
  have time := drawn.allParts (f := fun p => f p.1) .var hf.weaken
  exact replaceable_block (T := fun a (k : (μ a).Keys) => parts (ρ a) k (f a)) (V := fun a => (S a).partSpace)
    (fun a => isPart_replace (S a).ownLanes) (fun _ l => .inr (.inr l))
    (fun _ => Sum.inr_injective.comp Sum.inr_injective) l (fun a k => parts_after_lanes (ρ a) k (f a) (l a)) hidden
    h.whole.engine.points h.keys h.whole.partCoins (h.whole.partRank hf.fst)
    (.lam h.whole.lanes.shown PTime.var.inr.inr) hl time

/-- With the keys uniform and all else given, the revealed tables look uniform. -/
theorem keys_hide : Secure e (fun a => law fun k : (μ a).Keys => Routed.Maps.Keys.shown (ρ a) k (f a))
    fun a => unifIn (S a).space := by
  have entry := replaceable_entry (f := fun p => f p.1) (h.weaken (ι := fun a => (S a).Entry))
    hides.weaken hf.weaken .var
  have sharing := replaceable_sharing (f := fun p => f p.1)
    (h.weaken (ι := fun a => ((S a).In × (S a).Ty) × Option (Fin 3))) hides.weaken hf.weaken PTime.var.fst PTime.var.snd
  have lanes := replaceable_lanes (f := fun p => f p.1) (h.weaken (ι := fun a => (S a).lanes.Shown))
    hides.weaken hf.weaken .var
  have all := secure_of_three_kinds (T := fun a (k : (μ a).Keys) => parts (ρ a) k (f a)) entry sharing lanes
    (h.whole.partRank (c := fun a => (f a).c) hf.fst) h.whole.partCoins (V := fun a => (S a).partSpace)
    (rk := fun a => partRank (S a) (f a).c)
  exact secure_sums all (fun a => (S a).partTarget)
    (fun a k o => by convert Routed.Maps.Keys.shown_eq (ρ a) k (f a) o; rfl) (fun _ => Whole.space_eq)
    h.whole.engine.points h.whole.shown h.whole.partTarget

end

/-- **The revealed tables look uniform,** once the pads of the unselected ciphertexts are (Proposition 19.6). -/
theorem shown_hidden {c : ∀ a, (S a).Vec} {y : ∀ a, (S a).Open} (active : ∀ a, (S a).Active (c a) (y a))
    (hc : PTime e c) (hy : PTime e y) : Secure e (fun a => law fun p : (μ a).Coins × (S a).Idle =>
      Routed.Maps.shown (ρ a) (μ a) p.1 ((y a).1, (y a).2.1, (S a).idle (c a) (y a).2.2 p.2) (c a))
      fun a => unifIn (S a).space := by
  have each := keys_hide (h.weaken (ι := fun a => (S a).Halves × (S a).Idle)) hides.weaken
    (f := fun p => ⟨c p.1, y p.1, active p.1, p.2.1, p.2.2⟩) (hc.weaken.pair (hy.weaken.pair .var))
  exact (secure_each (Ω := fun a => (μ a).Keys) (β := fun a => (S a).Shown → (S a).Tb)
    (ν := fun a => unifIn (S a).space) each (h.halves.prod h.idle)).congr
    (fun a => Routed.Maps.law_shown (ρ a) (μ a) (active a)) fun _ => rfl

end NoAdvice.Shifts
