import SizeDepth.Basic
import SizeDepth.RAM.PolySpace
import SizeDepth.Uniform.Numbers

/-!
# The instructions of a uniform RAM

One machine computes the five maps of the processor together. To check one of them, a formula guesses all five values and
verifies that this machine prints them.
-/

noncomputable section

namespace SizeDepth.RAM

open Complexity

variable {Ω Ω' ι : Type} [Coded ι] {e : Ω → Tree} {e' : Ω' → Tree} {y : Ω → ι → Bool} {w n k d : Ω → ℕ}

theorem bounded_words (hw : PTime e w) : Bounded e fun ω => Word (w ω) :=
  let ⟨b, hb, le⟩ := SmallIf.lt_two_pow hw.pbound
  ⟨b, hb, fun ω s => le ω ⟨s.val.val⟩ s.val.isLt⟩

/-- The elements of `β ω` are obtained, in polynomial time, from the numbers of `O(w ω)` bits. -/
def Guessable (e : Ω → Tree) (β : Ω → Type) [∀ ω, Coded (β ω)] (w : Ω → ℕ) : Prop :=
  ∃ (c : ℕ) (decode : ∀ ω, ℕ → β ω), (PTime (ext e fun _ => Binary ℕ) fun p => decode p.1 p.2.val) ∧
    ∀ ω b, ∃ i < (2 ^ w ω) ^ c, b = decode ω i

section
variable {β : Ω → Type} [∀ ω, Coded (β ω)]

theorem Guessable.word (hw : PTime e w) : Guessable e (fun ω => Word (w ω)) w :=
  ⟨1, fun ω => wordOf (w ω), ptime_wordOf hw.weaken PTime.var, fun _ s => ⟨s.val.val, by simp, by simp⟩⟩

theorem Guessable.cons (hw : PTime e w) (h : Guessable e β w) : Guessable e (fun ω => Word (w ω) × β ω) w := by
  obtain ⟨c, decode, quick, onto⟩ := h
  have var : BTime (ext e fun _ => Binary ℕ) fun p => p.2.val := PTime.var
  refine ⟨c + 1, fun ω i => (wordOf (w ω) i, decode ω (i / 2 ^ w ω)), (ptime_wordOf hw.weaken var).pair
    (quick.pull (fun p : Σ _ : Ω, Binary ℕ => ⟨p.1, ⟨p.2.val / 2 ^ w p.1⟩⟩) (ptree_ext.node (var.div_two_pow hw.weaken))),
    fun ω ⟨s, b⟩ => ?_⟩
  obtain ⟨i, lt, rfl⟩ := onto ω b
  have high : (s.val.val + 2 ^ w ω * i) / 2 ^ w ω = i := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt s.val.isLt, Nat.zero_add]
  refine ⟨s.val.val + 2 ^ w ω * i, (Nat.div_lt_iff_lt_mul (y := (2 ^ w ω) ^ c) (Nat.two_pow_pos (w ω))).1 (by rwa [high]),
    Prod.ext (Binary.ext (Fin.ext ?_)) (congrArg (decode ω) high.symm)⟩
  exact ((Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt s.val.isLt)).symm

/-- To check a part of `f ω`, guess the whole. -/
theorem Guessable.checkable (h : Guessable e β w) (hw : PTime e w) (le : ∀ ω, w ω ≤ d ω) {f : ∀ ω, β ω}
    (graph : Definable (ext e β) (fun p => f p.1 = p.2) Empty (fun p => y p.1) (fun p => d p.1) fun _ => 0)
    (part : ∀ ω, β ω → ℕ) (hpart : BTime (ext e β) fun p => part p.1 p.2) :
    Checkable e (fun ω => part ω (f ω)) Empty y d fun _ => 0 := by
  obtain ⟨c, decode, quick, onto⟩ := h
  let φ (q : Σ _ : (Σ _ : Ω, Binary ℕ), Binary ℕ) : Σ ω, β ω := ⟨q.1.1, decode q.1.1 q.2.val⟩
  have hφ : PTree (ext (ext e fun _ => Binary ℕ) fun _ => Binary ℕ) fun q => ext e β (φ q) :=
    (ptree_ext.node quick).pull (fun q : Σ _ : (Σ _ : Ω, Binary ℕ), Binary ℕ => ⟨q.1.1, q.2⟩) (by ptree)
  refine (Definable.exists_lt (n := fun p : Σ _ : Ω, Binary ℕ => (2 ^ w p.1) ^ c)
    (P := fun p i => f p.1 = decode p.1 i ∧ part p.1 (decode p.1 i) = p.2.val) (by polytime)
    ((HasBits.of_le_two_pow fun _ => Nat.pow_le_pow_right Nat.two_pos (le _)).pow c)
    (.and (graph.pull φ hφ) (.of_pdec (.eqBinary (hpart.pull φ hφ) (by polytime))))).congr fun p => ?_
  obtain ⟨i, lt, eq⟩ := onto p.1 (f p.1)
  exact ⟨fun h => ⟨i, lt, eq, eq ▸ h⟩, fun ⟨_, _, eq, h⟩ => by rwa [← eq] at h⟩

end

/-- Formulas of depth `O(d)` check a map from two words to a word. -/
def CheckableMap (e : Ω → Tree) (w : Ω → ℕ) (F : ∀ ω, Word (w ω) → Word (w ω) → Word (w ω)) (y : Ω → ι → Bool) (d : Ω → ℕ) :
    Prop :=
  Checkable (ext e fun ω => Word (w ω) × Word (w ω)) (fun p => (F p.1 p.2.1 p.2.2).val.val) Empty (fun p => y p.1)
    (fun p => d p.1) fun _ => 0

theorem CheckableMap.apply {F : ∀ ω, Word (w ω) → Word (w ω) → Word (w ω)} (h : CheckableMap e w F y d) (hw : PTime e w)
    (φ : Ω' → Ω) (hφ : PTree e' fun ω => e (φ ω)) {s r : Ω' → ℕ} (hs : BTime e' s) (hr : BTime e' r) :
    Checkable e' (fun ω => (F (φ ω) (wordOf _ (s ω)) (wordOf _ (r ω))).val.val) Empty (fun ω => y (φ ω)) (fun ω => d (φ ω))
      fun _ => 0 :=
  Checkable.pull h (fun ω => ⟨φ ω, wordOf _ (s ω), wordOf _ (r ω)⟩)
    (hφ.node ((ptime_wordOf (hw.pull φ hφ) hs).pair (ptime_wordOf (hw.pull φ hφ) hr)))

/-- Formulas of depth `O(d)` check the five maps, for inputs of `n` bits with `k` bits in a cell. -/
structure CheckableMaps (R : RAM) (e : Ω → Tree) (w n k : Ω → ℕ) (y : Ω → ι → Bool) (d : Ω → ℕ) : Prop where
  start : CheckableMap e w (fun ω _ _ => R.start (w ω) (n ω) (k ω)) y d
  readAddress : CheckableMap e w (fun _ s _ => R.readAddress s) y d
  next : CheckableMap e w (fun _ => R.next) y d
  writeAddress : CheckableMap e w (fun _ s _ => R.writeAddress s) y d
  writeData : CheckableMap e w (fun _ s _ => R.writeData s) y d

/-- The values of the five maps. -/
abbrev Results (w : ℕ) : Type := Word w × Word w × Word w × Word w × Word w

/-- The maps of a uniform RAM are checked in polynomial depth. -/
theorem IsUniform.checkableMaps {R : RAM} (hR : R.IsUniform) (y : Ω → ι → Bool) (hw : PTime e w) (hn : BTime e n)
    (hk : BTime e k) : ∃ b, PBound e b ∧ ∀ d, (∀ ω, w ω ≤ d ω) → (∀ ω, b ω ≤ d ω) → CheckableMaps R e w n k y d := by
  obtain ⟨c, definable⟩ := InPolySpace.definable hR
  let e₁ := ext e fun ω => Word (w ω) × Word (w ω)
  have hw₁ : PTime e₁ fun p => w p.1 := hw.weaken
  have arguments : PTime e₁ fun p =>
      (⟨w p.1, p.2.1, p.2.2, ⟨n p.1⟩, ⟨k p.1⟩⟩ : Σ w : ℕ, Word w × Word w × Binary ℕ × Binary ℕ) :=
    PTree.node hw₁ (PTime.var.fst.pair (PTime.var.snd.pair (.pair hn.weaken hk.weaken)))
  have results : PTime (ext e₁ fun p => Results (w p.1)) fun q => q.2 := .var
  obtain ⟨b₁, hb₁, le₁⟩ := ((arguments.weaken.codeLength.pbound.add results.codeLength.pbound).pow c).exists_forall_le
    (have word := bounded_words hw₁; word.prod (word.prod (word.prod (word.prod word))))
  obtain ⟨b, hb, le⟩ := hb₁.exists_forall_le ((bounded_words hw).prod (bounded_words hw))
  refine ⟨b, hb, fun d wide deep => ?_⟩
  have five := ((((Guessable.word hw₁).cons hw₁).cons hw₁).cons hw₁).cons hw₁
  have check := five.checkable (y := fun p => y p.1) (d := fun p => d p.1) hw₁ (fun p => wide p.1)
    (f := fun p =>
      (R.start _ (n p.1) (k p.1), R.readAddress p.2.1, R.next p.2.1 p.2.2, R.writeAddress p.2.1, R.writeData p.2.1))
    ((definable _ arguments.weaken results).of_le (fun q => (le₁ q).trans ((le q.1).trans (deep _))) fun _ => le_rfl)
  exact ⟨check (fun _ r => r.1.val.val) results.fst, check (fun _ r => r.2.1.val.val) results.snd.fst,
    check (fun _ r => r.2.2.1.val.val) results.snd.snd.fst, check (fun _ r => r.2.2.2.1.val.val) results.snd.snd.snd.fst,
    check (fun _ r => r.2.2.2.2.val.val) results.snd.snd.snd.snd⟩

end SizeDepth.RAM
