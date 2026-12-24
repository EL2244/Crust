import NoAdvice.Method.FastTime
import NoAdvice.PublicKeys.Notions
import NoAdvice.PublicKeys.Reduction
import ThreeXors.PublicKeys.CompressingObfuscator.OneRandomTranslate

/-! # Compressed local encodings hide the circuit

The obfuscator compresses the local encodings of all the entries of a truth table. The hybrid argument takes one row at
a time. It prescribes the row directly, replaces its pseudorandom coins by uniform bits, and changes its data. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice.Compressing
open Pke Pke.Keys Unif Function
open scoped ContextFirst Fast

/-! ## What the adversary sees in the hybrids -/
section Views
variable {W I Ω K K' A R T B : Type} [Bits I] [Bits B] [Zero Ω] {r k : ℕ} (X : SeededTexts W I Ω K K' A R T)
  (w : Wires (B × I) r k)

/-- The seed of the columns, and one row of the k tables, with the data b. -/
def rowView (b : B) (q : K' × (Fin r → Ω)) : K' × (Fin k → I → F2) :=
  (q.1, w.row b (X.columns q.1) fun c => X.coin q.1 (q.2 c))

/-- The two seeds, and the compressed strings of the k tables. -/
def sheetView (data : W → B) (q : (K × K') × (W → Fin r → Ω) × (Fin k → R)) : (K × K') × (Fin k → T) :=
  (q.1, X.sheet w data (X.seeds q.1).2 q.2)

/-- The same, if the row x is prescribed to be the one in y. -/
def patchedView [DecidableEq W] (x : W) (data : W → B) (ω : W → Fin r → Ω) (y : K' × (Fin k → I → F2))
    (q : K × (Fin k → R)) : (K × K') × (Fin k → T) :=
  ((q.1, y.1), fun j => X.make (X.aux (q.1, y.1), (w.program data (X.columns y.1) ω j).patch x (y.2 j)) (q.2 j))

/-- The inputs of a cell program, written without a case distinction at the head. -/
theorem slot_eq (data : W → B) (ω : W → Fin r → Ω) (s : (Idx B ⊕ Idx I) ⊕ Fin r ⊕ F2) : Keys.slot data ω s =
    (fun x => s.elim (fun _ => 0) (Sum.elim (ω x) fun _ => 0),
      fun x => s.elim (Sum.elim (bit · (data x)) fun _ => 0) (Sum.elim (fun _ => 0) fun c => c),
      fun i => s.elim (Sum.elim (fun _ => 0) (bit · i)) fun _ => 0) := by
  obtain (_ | _) | _ | _ := s <;> rfl

variable [DecidableEq W] [Finite W] [Finite Ω] [Finite K] [Nonempty K] [Finite K'] [Nonempty K'] [Finite R] [Nonempty R]

/-- The coins of the row x may be drawn apart from those of the other rows. -/
theorem law_sheetView (x : W) (data : W → B) :
    law (sheetView X w data) = (unif ((W → Fin r → Ω) × K' × (Fin r → Ω))).bind fun ξ =>
      law fun q : K × (Fin k → R) => sheetView X w data ((q.1, ξ.2.1), update ξ.1 x ξ.2.2, q.2) := by
  rw [← law_comp (isPart_update x).fst.snd.law_set,
    ← law_equiv (Ω' := ((W → Fin r → Ω) × K' × (Fin r → Ω)) × K × (Fin k → R))
      ⟨fun q => (((q.2.1, q.1.2.1), q.1.1, q.2.2), q.1.2.2), fun q => ((q.1.2.1, q.1.1.2, q.2), q.1.1.1, q.1.2.2),
        fun _ => rfl, fun _ => rfl⟩]
  exact law_prod _

theorem law_patchedView (x : W) (data : W → B) (b : B) :
    ((unif _).bind fun ω => (law (rowView X w b)).bind fun y => law (patchedView X w x data ω y)) =
      (unif ((W → Fin r → Ω) × K' × (Fin r → Ω))).bind fun ξ =>
        law (patchedView X w x data ξ.1 (rowView X w b ξ.2)) := by
  rw [unif_prod (Ξ := W → Fin r → Ω)]
  rfl

end Views

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {W I Ω K K' A R T B Y : α → Type} {r k : α → ℕ}
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Bits (I a)] [∀ a, Coded (Idx (I a))]
  [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Zero (Ω a)] [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Nonempty (K a)]
  [∀ a, Coded (K' a)] [∀ a, Finite (K' a)] [∀ a, Nonempty (K' a)] [∀ a, Coded (A a)]
  [∀ a, Coded (R a)] [∀ a, Finite (R a)] [∀ a, Nonempty (R a)] [∀ a, Coded (T a)]
  {X : ∀ a, SeededTexts (W a) (I a) (Ω a) (K a) (K' a) (A a) (R a) (T a)}

variable (e X) in
/-- The compression scheme X is secure against algorithms, its maps are computed, and its coins can be drawn. -/
structure SecureTexts : Prop where
  points : Listed e W ∧ Listed e I ∧ PBits e I
  coins : Coins e Ω ∧ Coins e K ∧ Coins e K' ∧ Coins e R
  time : (PTime e fun a => (0 : Ω a)) ∧ (PTime (ext e fun a => K' a × Ω a) fun p => (X p.1).coin p.2.1 p.2.2) ∧
    (PTime (ext e K') fun p => (X p.1).columns p.2) ∧ (PTime (ext e fun a => K a × K' a) fun p => (X p.1).aux p.2) ∧
    PTime (ext e fun a => (A a × Cellwise (W a) (I a) (Ω a)) × R a) fun p => (X p.1).make p.2.1 p.2.2
  zero : ∀ a k', (X a).coin k' 0 = 0
  /-- On the selected columns, the coins of a row look uniform. -/
  coin : Secure e (fun a => law fun p : K' a × Ω a => (p.1, (X a).columns p.1 * (X a).coin p.1 p.2))
    fun a => law fun p : K' a × (I a → F2) => (p.1, (X a).columns p.1 * p.2)
  /-- Programs with the same table are compressed to strings that look alike. -/
  make : Secure (sub (ext e fun a => K' a × Cellwise (W a) (I a) (Ω a) × Cellwise (W a) (I a) (Ω a))
      fun p => p.2.2.1.table ((X p.1).coin p.2.1) = p.2.2.2.table ((X p.1).coin p.2.1))
    (fun p => law fun q : K p.1.1 × R p.1.1 => (q.1, (X p.1.1).make ((X p.1.1).aux (q.1, p.1.2.1), p.1.2.2.1) q.2))
    fun p => law fun q : K p.1.1 × R p.1.1 => (q.1, (X p.1.1).make ((X p.1.1).aux (q.1, p.1.2.1), p.1.2.2.2) q.2)

/-! ## The hybrid argument -/
namespace SecureTexts
section Sheet
variable [∀ a, Bits (B a)] [∀ a, Coded (B a)] [∀ a, Coded (Idx (B a))] {w : ∀ a, Wires (B a × I a) (r a) (k a)}
  {g : ∀ a, B a × I a → Y a} (h : SecureTexts e X) (hB : PBits e B) (hr : PTime e r) (hk : PTime e k) (hw : PTime e w)
include h hB hr hk hw

theorem ptime_program : PTime (ext e fun a => (W a → B a) × (I a → F2) × (W a → Fin (r a) → Ω a) × Fin (k a))
    fun p => (w p.1).program p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  obtain ⟨⟨_, _, _⟩, -, ⟨_, -⟩, -, -, -⟩ := h
  have : PTime (ext e fun a => (W a → B a) × (W a → Fin (r a) → Ω a) × ((Idx (B a) ⊕ Idx (I a)) ⊕ Fin (r a) ⊕ F2))
      fun p => Keys.slot p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [slot_eq]
    ptime
  unfold Wires.program
  simp only [Pi.zero_def]
  ptime

theorem ptime_enc : PTime (ext e fun a => (B a × I a) × V (r a)) fun p => (w p.1).enc p.2.1 p.2.2 := by
  have := h.points.2.2
  unfold Wires.enc Keys.cubic
  rw [Function.id_def]
  ptime

theorem ptime_row : PTime (ext e fun a => B a × (I a → F2) × (Fin (r a) → I a → F2))
    fun p => (w p.1).row p.2.1 p.2.2.1 p.2.2.2 := by
  have := h.points.2.1
  have := h.ptime_enc hB hr hk hw
  unfold Wires.row
  ptime

/-- One row of the tables hides its data. With uniform coins, it consists of independent local encodings. -/
theorem row (hides : HidesInput e g fun a => (w a).enc) :
    HidesInput e (fun a b i => g a (b, i)) fun a => rowView (X a) (w a) := by
  have := h.ptime_enc hB hr hk hw
  have := h.ptime_row hB hr hk hw
  obtain ⟨⟨-, _, -⟩, ⟨_, -, _, -⟩, ⟨-, _, _, -, -⟩, -, coin, -⟩ := h
  have coins := Secure.samples (e := e) (ι := fun a => Fin (r a)) (fun a _ k ω => (X a).columns k * (X a).coin k ω)
    (fun a _ k τ => (X a).columns k * τ) coin.weaken
  have uniform : Secure (ext e B) (fun p => law (rowView (X p.1) (w p.1) p.2))
      fun p => law fun q : K' p.1 × (I p.1 → V (r p.1)) =>
        (q.1, fun j i => (X p.1).columns q.1 i * (w p.1).enc (p.2, i) (q.2 i) j) := by
    refine coins.through (fun p => p.1) (fun p y => (y.1, (w p.1).row p.2 ((X p.1).columns y.1) y.2))
      (fun _ => ?_) fun p => ?_ <;> simp only [law_map, Wires.row_mul]
    · rfl
    · exact law_comp_snd (fun _ => law_bijective (Equiv.piComm fun _ _ => F2).bijective)
        fun q => (q.1, (w p.1).row p.2 ((X p.1).columns q.1) q.2)
  refine Secure.trans (uniform.pull fun p => ⟨p.1.1, p.1.2.1⟩)
    (Secure.trans ?_ (uniform.pull fun p => ⟨p.1.1, p.1.2.2⟩).symm)
  exact Secure.step (Secure.pi (fun p i => (w p.1.1).enc (p.1.2.1, i)) (fun p i => (w p.1.1).enc (p.1.2.2, i))
    (Secure.pull hides fun q => ⟨⟨q.1.1.1, (q.1.1.2.1, q.2), q.1.1.2.2, q.2⟩, congrFun q.1.2 q.2⟩))
    fun p k y => (k, fun j i => (X p.1.1).columns k i * y i j)

/-- One row may be prescribed instead of computed, since the tables stay the same. -/
theorem prescribe_row [∀ a, DecidableEq (W a)] : Secure (ext e fun a => W a × (W a → B a) × B a)
    (fun p => law (sheetView (X p.1) (w p.1) (update p.2.2.1 p.2.1 p.2.2.2)))
    fun p => (unif _).bind fun ω => (law (rowView (X p.1) (w p.1) p.2.2.2)).bind fun y =>
      law (patchedView (X p.1) (w p.1) p.2.1 p.2.2.1 ω y) := by
  have := h.ptime_program hB hr hk hw
  have := h.ptime_row hB hr hk hw
  obtain ⟨⟨_, _, -⟩, ⟨_, -, _, _⟩, ⟨-, _, _, _, _⟩, zero, -, make⟩ := h
  have many := Secure.samples (ι := fun p => Fin (k p.1.1))
    (e := sub (ext e fun a =>
        K' a × (Fin (k a) → Cellwise (W a) (I a) (Ω a)) × (Fin (k a) → Cellwise (W a) (I a) (Ω a)))
      fun p => ∀ j, (p.2.2.1 j).table ((X p.1).coin p.2.1) = (p.2.2.2 j).table ((X p.1).coin p.2.1))
    (fun p j κ => (X p.1.1).make ((X p.1.1).aux (κ, p.1.2.1), p.1.2.2.1 j))
    (fun p j κ => (X p.1.1).make ((X p.1.1).aux (κ, p.1.2.1), p.1.2.2.2 j))
    (make.pull fun q => ⟨⟨q.1.1.1, q.1.1.2.1, q.1.1.2.2.1 q.2, q.1.1.2.2.2 q.2⟩, q.1.2 q.2⟩)
  exact many.reduction (fun p => (W p.1 → Fin (r p.1) → Ω p.1) × K' p.1 × (Fin (r p.1) → Ω p.1))
    (fun p ξ => ⟨⟨p.1, ξ.2.1,
        fun j => (w p.1).program (update p.2.2.1 p.2.1 p.2.2.2) ((X p.1).columns ξ.2.1) (update ξ.1 p.2.1 ξ.2.2) j,
        fun j => ((w p.1).program p.2.2.1 ((X p.1).columns ξ.2.1) ξ.1 j).patch p.2.1
          ((rowView (X p.1) (w p.1) p.2.2.2 ξ.2).2 j)⟩,
      fun j => (Wires.table_patch (zero p.1 ξ.2.1) (fun _ ne => update_of_ne ne ..) ξ.2.2 j).trans
        (by rw [update_self]; rfl)⟩)
    (fun _ ξ y => ((y.1, ξ.2.1), y.2)) (fun p => law_sheetView (X p.1) (w p.1) p.2.1 _)
    (fun p => law_patchedView (X p.1) (w p.1) p.2.1 p.2.2.1 p.2.2.2) (by unfold Cellwise.patch rowView; ptree)

/-- The compressed strings hide the data of all the rows. -/
theorem sheet (hides : HidesInput e g fun a => (w a).enc) :
    HidesInput e (fun a (data : W a → B a) x i => g a (data x, i)) fun a => sheetView (X a) (w a) := by
  classical
  have step : Secure (sub (ext e fun a => W a × (W a → B a) × B a × B a)
        fun p => (fun i => g p.1 (p.2.2.2.1, i)) = fun i => g p.1 (p.2.2.2.2, i))
      (fun p => law (sheetView (X p.1.1) (w p.1.1) (update p.1.2.2.1 p.1.2.1 p.1.2.2.2.1)))
      fun p => law (sheetView (X p.1.1) (w p.1.1) (update p.1.2.2.1 p.1.2.1 p.1.2.2.2.2)) := by
    have patch := h.prescribe_row hB hr hk hw
    refine Secure.trans (patch.pull fun p => ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1⟩)
      (Secure.trans ?_ (patch.pull fun p => ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.2⟩).symm)
    have := h.ptime_program hB hr hk hw
    have row := h.row hB hr hk hw hides
    obtain ⟨⟨_, _, -⟩, ⟨_, _, -, _⟩, ⟨-, -, _, _, _⟩, -, -, -⟩ := h
    exact Secure.reduction_random row (fun p => W p.1.1 → Fin (r p.1.1) → Ω p.1.1)
      (fun p _ => ⟨⟨p.1.1, p.1.2.2.2⟩, p.2⟩) (fun p => patchedView (X p.1.1) (w p.1.1) p.1.2.1 p.1.2.2.1)
      (fun _ => rfl) (fun _ => rfl) (hf := by unfold patchedView Cellwise.patch; ptime)
  have := h.points.1
  refine Secure.congr (Secure.chain_insert (ι := fun p => W p.1.1) (fun _ _ => 0)
    (fun p U => law (sheetView (X p.1.1) (w p.1.1) fun x => if x ∈ U then p.1.2.1 x else p.1.2.2 x)) ?_)
    (fun _ => by simp) fun _ => by simp
  refine Secure.congr (step.pull fun q => ⟨⟨q.1.1.1.1, q.1.2.1,
    fun x => if x ∈ q.1.2.2 then q.1.1.1.2.1 x else q.1.1.1.2.2 x, q.1.1.1.2.1 q.1.2.1, q.1.1.1.2.2 q.1.2.1⟩,
    congrFun q.1.1.2 q.1.2.1⟩) ?_ ?_
  all_goals
    refine fun q => congrArg (fun data => law (sheetView _ _ data)) (funext fun x => ?_)
    by_cases same : x = q.1.2.1 <;> simp [same, q.2.1]

end Sheet

/-- **One copy of the obfuscation hides the description.** The public translation is drawn, and the sheets, which share
their seeds, are replaced one at a time. -/
theorem copy {C Z : α → Type} [∀ a, Bits (W a)] [∀ a, Coded (Idx (W a))] [∀ a, AddCommGroup (W a)]
    [∀ a, AddCommGroup (I a)] [∀ a, Bits (C a)] [∀ a, Coded (C a)] [∀ a, Coded (Idx (C a))] [∀ a, Bits (Z a)]
    [∀ a, Coded (Z a)] [∀ a, Coded (Idx (Z a))] [∀ a, Fintype (Z a)]
    {w : ∀ a, Wires ((C a × (W a × I a) × Z a × W a) × I a) (r a) (k a)} {f : ∀ a, C a × Z a × W a × I a → Y a}
    (h : SecureTexts e X) (hides : HidesInput e (fun a => shifted (f a)) fun a => (w a).enc)
    (hB : PBits e fun a => C a × (W a × I a) × Z a × W a) (hZ : Listed e Z) (hr : PTime e r) (hk : PTime e k)
    (hw : PTime e w) : HidesInput e (fun a c x => f a (c, x)) fun a => (X a).copy (w a) := by
  have := h.ptime_program hB hr hk hw
  have sheet := h.sheet hB hr hk hw hides
  obtain ⟨⟨hW, hI, -⟩, ⟨_, _, _, _⟩, ⟨-, -, _, _, _⟩, -, -, -⟩ := h
  have := Coins.of_listed hW
  have := Coins.of_listed hI
  refine Secure.law_prod ?_
  exact Secure.map (Secure.samples (ι := fun q => Z q.1.1.1)
    (fun q z κ => (X q.1.1.1).sheet (w q.1.1.1) (fun x => (q.1.1.2.1, q.2, z, x)) ((X q.1.1.1).seeds κ).2)
    (fun q z κ => (X q.1.1.1).sheet (w q.1.1.1) (fun x => (q.1.1.2.2, q.2, z, x)) ((X q.1.1.1).seeds κ).2)
    (Secure.pull sheet fun q =>
      ⟨⟨q.1.1.1.1, fun x => (q.1.1.1.2.1, q.1.2, q.2, x), fun x => (q.1.1.1.2.2, q.1.2, q.2, x)⟩,
        funext₂ fun _ _ => congrFun q.1.1.2 _⟩)
    (hX := by unfold SeededTexts.sheet SeededTexts.seeds; ptime)
    (hY := by unfold SeededTexts.sheet SeededTexts.seeds; ptime)) fun q y => (q.2, y)

end SecureTexts
end NoAdvice.Compressing
