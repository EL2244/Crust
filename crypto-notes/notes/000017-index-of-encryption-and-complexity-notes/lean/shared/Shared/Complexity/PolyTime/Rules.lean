import Shared.Complexity.PolyTime.Binary.ZMod
import Shared.Complexity.PolyTime.Search.Graphs

/-! Rules for numerals, rounding, extrema and a few more operations on lists and options. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] {m n q : α → ℕ}

/-! ## Numerals in a type that depends on the input -/

@[ptime] theorem PTime.numeral [∀ a, CommRing (β a)] (k : ℕ) [k.AtLeastTwo] (h : PAdd e β) (h' : PMul e β) :
    PTime e fun a => (OfNat.ofNat k : β a) := PTime.natCast h h' (.const k)
@[ptime, polytime] theorem PTime.finNumeral [∀ a, NeZero (n a)] (k : ℕ) (hn : PTime e n) :
    PTime e fun a => (OfNat.ofNat k : Fin (n a)) := hn.finOfNat (.const k)
@[ptime] theorem BTime.numeralZMod [∀ a, NeZero (q a)] (k : ℕ) [k.AtLeastTwo] (hq : BTime e q) :
    BTime e fun a => (OfNat.ofNat k : ZMod (q a)) := hq.natCastZMod (.const k)

/-! ## Numbers -/

@[ptime] theorem PTime.xorNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a ^^^ n a := by
  refine (hm.btime.xor hn.btime).ptime (((PBound.const 2).mul (hm.addNat hn).succ.pbound).of_le fun a => ?_)
  obtain ⟨k, lt, le⟩ := exists_le_pow_le_mul (b := 2) (x := (m a + n a).succ) (by decide) (Nat.succ_pos _)
  exact (Nat.xor_lt_two_pow (n := k) (by omega) (by omega)).le.trans le
@[ptime] theorem PTime.orNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a ||| n a := by
  refine (hm.btime.or hn.btime).ptime (((PBound.const 2).mul (hm.addNat hn).succ.pbound).of_le fun a => ?_)
  obtain ⟨k, lt, le⟩ := exists_le_pow_le_mul (b := 2) (x := (m a + n a).succ) (by decide) (Nat.succ_pos _)
  exact (Nat.or_lt_two_pow (n := k) (by omega) (by omega)).le.trans le
@[ptime] theorem PTime.andNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a &&& n a :=
  (hm.btime.and hn.btime).ptime (hm.pbound.of_le fun _ => Nat.and_le_left)
@[ptime] theorem PTime.shiftRightNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a >>> n a :=
  (hm.btime.shiftRight hn).ptime (hm.pbound.of_le fun _ => Nat.shiftRight_le ..)
@[ptime] theorem PDec.modEqNat (hq : BTime e q) (hm : BTime e m) (hn : BTime e n) :
    PDec e fun a => m a ≡ n a [MOD q a] := PDec.eqBinary (hm.modNat hq) (hn.modNat hq)
@[ptime] theorem PDec.modEqInt {q x y : α → ℤ} (hq : BTime e q) (hx : BTime e x) (hy : BTime e y) :
    PDec e fun a => x a ≡ y a [ZMOD q a] := PDec.eqBinary (hx.emodInt hq) (hy.emodInt hq)
@[polytime] theorem PDec.evenBinary (hn : BTime e n) : PDec e fun a => Even (n a) :=
  (PDec.eqBinary (hn.modNat (.const 2)) (.const 0)).congr fun _ => Nat.even_iff
@[polytime] theorem PDec.oddBinary (hn : BTime e n) : PDec e fun a => Odd (n a) :=
  (PDec.eqBinary (hn.modNat (.const 2)) (.const 1)).congr fun _ => Nat.odd_iff
@[polytime] theorem PTime.negOnePow (hn : PTime e n) : PTime e fun a => (-1 : ℤ) ^ n a :=
  ((BTime.const (-1 : ℤ)).powInt hn).ptimeInt ((PBound.const 1).of_le fun _ => by simp [Int.natAbs_pow])

@[ptime] theorem PTime.zmodValMinAbs [∀ a, NeZero (q a)] {x : ∀ a, ZMod (q a)} (hq : PTime e q) (hx : PTime e x) :
    PTime e fun a => (x a).valMinAbs := PTime.congr (by polytime) fun a => ZMod.valMinAbs_def_pos (x a)

attribute [ptime] PDec.leRat PDec.ltRat

/-- Rounding a rational number of polynomial size. -/
theorem PTime.natFloorRat {r : α → ℚ} (hr : BTime e r) (hn : PBound e n) (le : ∀ a, r a ≤ n a) :
    PTime e fun a => ⌊r a⌋₊ :=
  (hr.floorRat.toNat.congr fun _ => (Int.floor_toNat _).symm).ptime (hn.of_le fun a => Nat.floor_le_of_le (le a))
theorem PTime.natCeilRat {r : α → ℚ} (hr : BTime e r) (hn : PBound e n) (le : ∀ a, r a ≤ n a) :
    PTime e fun a => ⌈r a⌉₊ :=
  (hr.ceilRat.toNat.congr fun _ => (Int.ceil_toNat _).symm).ptime (hn.of_le fun a => Nat.ceil_le.2 (le a))

@[ptime] theorem PTime.finSuccAbove {p : ∀ a, Fin (n a + 1)} {i : ∀ a, Fin (n a)} (hp : PTime e p) (hi : PTime e i) :
    PTime e fun a => (p a).succAbove (i a) := by polytime [Fin.succAbove]

/-! ## Lists, options and finite sets -/

variable {l : ∀ a, List (β a)}

@[ptime] theorem PTime.listDedup [∀ a, DecidableEq (β a)] (hl : PTime e l) : PTime e fun a => (l a).dedup :=
  .listRecursion (σ := fun _ s => s.dedup) (fun _ x s r => if x ∈ s then r else x :: r)
    (fun _ x s => by split_ifs with h <;> simp [h]) (.list hl.length.pbound (.mem hl))
    (fun _ s hs => have sub := (List.dedup_sublist s).trans hs.sublist; ⟨sub.length_le, fun _ h => sub.subset h⟩)
    hl .nil (by polytime)
@[ptime] theorem PTime.listGetElem! {β : Type} [Coded β] [Inhabited β] {l : α → List β} (hl : PTime e l) (hn : PTime e n) :
    PTime e fun a => (l a)[n a]! := (hl.getD hn (.const default)).congr fun _ => by simp
@[ptime] theorem PTime.optionMonadBind {o : ∀ a, Option (β a)} {f : ∀ a, β a → Option (γ a)} (ho : PTime e o)
    (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => o a >>= f a := ho.optionBind hf
@[ptime] theorem PTime.optionPure {x : ∀ a, β a} (hx : PTime e x) : PTime e fun a => (pure (x a) : Option (β a)) := hx.some

/-- The member of a computed finite set that a decidable property singles out. -/
theorem PTime.of_unique_mem {s : ∀ a, Finset (β a)} {x : ∀ a, β a} {p : ∀ a, β a → Prop} (hs : PTime e s)
    (hp : PDec (ext e β) fun y => p y.1 y.2) (mem : ∀ a, x a ∈ s a) (unique : ∀ a, ∀ y ∈ s a, p a y ↔ y = x a) : PTime e x :=
  PTime.of_unique (p := fun a (y : {y // y ∈ s a}) => p a y.1) (f := fun a => ⟨x a, mem a⟩) (.coeFinset hs) (by polytime)
    fun a y => (unique a y.1 y.2).trans (by simp [Subtype.ext_iff])

variable [∀ a, LinearOrder (β a)] {s : ∀ a, Finset (β a)} {h : ∀ a, (s a).Nonempty}

@[ptime] theorem PTime.finsetMin (hs : PTime e s) (hle : PDec (ext e fun a => β a × β a) fun p => p.2.1 ≤ p.2.2) :
    PTime e fun a => (s a).min' (h a) :=
  .of_unique_mem (p := fun a y => ∀ z ∈ s a, y ≤ z) hs (by polytime) (fun _ => Finset.min'_mem ..) fun _ _ hy =>
    ⟨fun le => le_antisymm (le _ (Finset.min'_mem ..)) (Finset.min'_le _ _ hy), fun eq _ hz => eq ▸ Finset.min'_le _ _ hz⟩
@[ptime] theorem PTime.finsetMax (hs : PTime e s) (hle : PDec (ext e fun a => β a × β a) fun p => p.2.1 ≤ p.2.2) :
    PTime e fun a => (s a).max' (h a) :=
  .of_unique_mem (p := fun a y => ∀ z ∈ s a, z ≤ y) hs (by polytime) (fun _ => Finset.max'_mem ..) fun _ _ hy =>
    ⟨fun le => le_antisymm (Finset.le_max' _ _ hy) (le _ (Finset.max'_mem ..)), fun eq _ hz => eq ▸ Finset.le_max' _ _ hz⟩

end Complexity
