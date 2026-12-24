import NoAdvice.Tools.RowsShown
import NoAdvice.Tools.SharedKey

/-! # The rows are pseudorandom

Three steps lead from the rows of one program to all rows. Copies that share their columns are glued along a set Sg of
coordinates. The common factors are renamed. And each row is made blind to a further set, by setting those coordinates
to zero. Each step is a computed map. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
reuse Pke.IndependentFactors in ThreeXors.IndependentFactors.Rows.GluingCopiesOfRows :
  glue glue_mem law_glueBl
reuse Pke.IndependentFactors.Rows in ThreeXors.IndependentFactors.Rows.GluingCopiesOfRows : sample law_glue_sample
reuse Pke.IndependentFactors in ThreeXors.IndependentFactors.Rows.ExtendingAndRestrictingRows : law_cut

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X W Jx I Name Name' Col Mask : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Jx a)]
  [∀ a, Fintype (Jx a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)]
  [∀ a, Coded (Name' a)] [∀ a, Fintype (Name' a)] [∀ a, Coded (Col a)] [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)]
  [∀ a, Fintype (Mask a)] {G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)}

/-- Common factors A can be drawn with which the rows, one for each element of I, look uniform. -/
def RowsPlain (e : α → Unif.Tree) (G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)) (I : α → Type) [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] : Prop :=
  ∃ (Ω : α → Type) (_ : ∀ a, Coded (Ω a)) (_ : ∀ a, Finite (Ω a)) (_ : ∀ a, Nonempty (Ω a))
    (A : ∀ a, Ω a → Name a → Table (X a)), Coins e Ω ∧ PTime (ext e Ω) (fun p => A p.1 p.2) ∧
    (∀ a ω y, A a ω y ∈ Bl ((G a).common (.inl y))) ∧
    Secure e (fun a => law fun (p : (Ω a × ∀ w, Bl ((G a).common (.inr w))) × (I a → ∀ m, Bl ((G a).mask m)) ×
        (I a → ∀ y, Bl ((G a).own y))) i => ∑ m, (p.2.1 i m : Table (X a)) +
          ∑ y, (p.2.2 i y : Table (X a)) * y.elim (A a p.1.1) fun w => (p.1.2 w : Table (X a)))
      fun a => law fun (t : I a → Bl (G a).base) i => (t i : Table (X a))

/-- Take one copy of the rows for each value of the coordinates in Sg, all with the same columns. They look uniform
together, because each does beside the columns. Glued together, they are rows whose windows no longer contain Sg. -/
theorem RowsShown.glued (h : RowsShown e G I) (Sg : ∀ a, Finset (X a)) (base : ∀ a, Sg a ⊆ (G a).base)
    (common : ∀ a y, Sg a ⊆ (G a).common y) (own : ∀ a y, Sg a ⊆ (G a).own (.inl y))
    (mask : ∀ a m, Sg a ⊆ (G a).mask m) (hZ : Unif.Listed e fun a => X a → F2) (hI : Unif.Listed e I)
    (names : Unif.Listed e Name) (hG : PTime e G) (hSg : PTime e Sg) :
    RowsPlain e (fun a => (G a).erase (Sg a)) I := by
  obtain ⟨Ω, _, _, _, A, hΩ, hA, mem, h⟩ := h
  have := listed_sum_right (ptime_rowsCommon hG).listed
  have := (ptime_rowsMask hG).listed
  have := listed_coordinates hZ
  have values : Unif.Listed e fun a => Sg a → F2 := .tables (by ptime) ((pbound_points hZ).of_le fun a =>
    Nat.pow_le_pow_right two_pos (by simpa using Finset.card_le_univ (Sg a)))
  have copies := secure_many_samples (fun a (C : Col a → I a → Bl (G a).base) w i => (C w i : Table (X a)))
    (fun a => sample (G a) (A a)) (fun a (t : I a → Bl (G a).base) i => (t i : Table (X a))) h values
    (hf := by unfold sample; ptime)
  have eq (a) (f : (Sg a → F2) → Table (X a)) : glue (Sg a) f = fun x => f (fun c => x c) x := rfl
  exact ⟨fun a => (Sg a → F2) → Ω a, inferInstance, inferInstance, inferInstance,
    fun a ω y => glue (Sg a) fun s => A a (ω s) y, by ptime, by simp only [eq]; ptime,
    fun a ω y => glue_mem fun _ => mem a _ y,
    (copies.map (fun a t i => glue (Sg a) fun s => t s i) (by simp only [eq]; ptime)).congr
      (fun a => law_glue_sample (A a) (common a) (own a) (mask a))
      fun a => (law_comp (law_family_pi fun _ => law_glueBl (base a)) _).symm⟩

omit [∀ a, DecidableEq (X a)] [∀ a, Coded (Col a)] [∀ a, Coded (Mask a)] in
/-- The common factors may be renamed. -/
theorem RowsPlain.rename (h : RowsPlain e G I) (f : ∀ a, Name' a ≃ Name a) (hf : PTime e fun a y => f a y)
    {G' : ∀ a, Rows (X a) (Name' a) (Col a) (Mask a)} (eq : ∀ a, G' a =
      ⟨(G a).base, fun y => (G a).common (y.map (f a) id), fun y => (G a).own (y.map (f a) id), (G a).mask⟩) :
    RowsPlain e G' I := by
  obtain rfl := funext eq
  obtain ⟨Ω, c, _, _, A, hΩ, hA, mem, h⟩ := h
  have := hf.listed
  have := hf.unlam
  refine ⟨Ω, c, inferInstance, inferInstance, fun a ω y => A a ω (f a y), hΩ, by ptime, fun a ω y => mem a ω _,
    h.congr (fun a => ?_) fun _ => rfl⟩
  let g := (f a).sumCongr (.refl (Col a))
  refine (law_comp_snd (fun _ => law_pair_unif law_id fun _ => law_pi_unif fun _ : I a =>
    law_bijective (Equiv.piCongrLeft (fun y => Bl ((G a).own y)) g).symm.bijective) _).symm.trans
    (law_congr fun p => funext fun i => congrArg _ (Fintype.sum_equiv g _ _ fun y => by cases y <;> rfl))

omit [∀ a, Coded (Col a)] [∀ a, Coded (Mask a)] in
/-- Row i may be made blind to a further set `E a i`, to which the common factors are blind already. -/
theorem RowsPlain.blind (h : RowsPlain e G I) {E : ∀ a, I a → Finset (X a)} (inside : ∀ a i y, E a i ⊆ (G a).common y)
    (hZ : Unif.Listed e fun a => X a → F2) (hE : PTime e E) : RowsHide e G E := by
  obtain ⟨Ω, c, _, _, A, hΩ, hA, mem, h⟩ := h
  have := hE.listed
  refine ⟨Ω, c, inferInstance, inferInstance, A, hΩ, hA, mem,
    (h.map fun a t i x => t i (zeroOn (E a i) x)).congr (fun a => ?_)
      fun a => (law_comp (law_pi_unif fun i => law_cut (G a).base (E a i)) _).symm⟩
  have masks := law_pi_unif fun i => law_pi_unif fun m => law_cut ((G a).mask m) (E a i)
  have owns := law_pi_unif fun i => law_pi_unif fun y => law_cut ((G a).own y) (E a i)
  rw [← law_comp_snd fun _ => law_pair_unif masks fun _ => owns, law_map]
  refine law_congr fun p => funext₂ fun i x => ?_
  have fixed (y : Name a ⊕ Col a) : y.elim (A a p.1.1) (fun w => (p.1.2 w : Table (X a))) (zeroOn (E a i) x) =
      y.elim (A a p.1.1) (fun w => (p.1.2 w : Table (X a))) x := by
    refine Bl.apply_zeroOn (Bl.mono ?_ (inside a i y)) x
    cases y
    exacts [mem _ _ _, (p.1.2 _).2]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, fixed]
  rfl

/-- Since every item has all the gates Jx, the glued rows of the program are all the rows. -/
theorem rows_eq_erase {X W Jx : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Jx] (T : PadTree X)
    (rank : Jx → ℕ) {D Sg : Finset X} (disjoint : Disjoint D Sg) (S : RowName T W Jx → Finset X) :
    let f := Equiv.sumProdDistrib (W × W) (Item T W × Jx) T.Node
    let G := (wireRows T (wiring (Item T W) rank) (D ∪ Sg) fun u y => S (u.map (·, y) (·, y))).erase Sg
    rows T W Jx D Sg S = ⟨G.base, fun y => G.common (y.map f.symm id), fun y => G.own (y.map f.symm id), G.mask⟩ := by
  intro f G
  have off (x) : x ∈ D → x ∉ Sg := fun hx => Finset.disjoint_left.1 disjoint hx
  have left (i) : f.symm (.inl i) = (.inl i.1, i.2) := rfl
  have right (g) : f.symm (.inr g) = (.inr g.1, g.2) := rfl
  rw [rows, Rows.mk.injEq]
  refine ⟨(Finset.union_sdiff_cancel_right disjoint).symm, funext ?_, funext ?_, funext ?_⟩
  · rintro ((i | g) | p | γ) <;> ext x <;> have := off x <;>
      simp [G, left, right, Rows.erase, wireRows, itemWin, PadTree.win, Wiring.wireItem] <;> tauto
  · rintro ((i | g) | u) <;> ext x <;> have := off x <;>
      simp [G, left, right, Rows.erase, wireRows, PadTree.win] <;> tauto
  · rintro ⟨l, _ | i⟩ <;> ext x <;> have := off x <;>
      simp [G, Rows.erase, wireRows, itemWin, PadTree.win] <;> tauto

variable {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {idx cap : α → ℕ}

omit [HasInput α] in
/-- The windows of the rows of a program are computed. -/
theorem ptime_wireRows {w : ∀ a, Wiring (Item (T a) (W a))} [∀ a, Coded (w a).Gate] {D : ∀ a, Finset (X a)}
    {S : ∀ a, (w a).Wire (W a) → (T a).Node → Finset (X a)} (hZ : Unif.Listed e fun a => X a → F2) (hT : UPadTree e T)
    (hW : Unif.Listed e W) (item : PTime e fun a => (w a).item) (hD : PTime e D) (hS : PTime e S)
    (items : PTime e fun a => itemWin (T a) (D a) fun p => S a (.inl p)) :
    PTime e fun a => wireRows (T a) (w a) (D a) (S a) := by
  have := listed_coordinates hZ
  have := item.listed
  have sum {f : ∀ a, (w a).Wire (W a) × (T a).Node ⊕ (w a).Wire (W a) → Finset (X a)}
      (left : PTime e fun a y => f a (.inl y)) (right : PTime e fun a u => f a (.inr u)) : PTime e f :=
    (left.sumElimTable right).congr fun _ => funext fun y => by cases y <;> rfl
  refine ptime_rows_of hD (sum ?_ ?_) (sum ?_ ?_) ?_ <;> dsimp only [wireRows, Wiring.wireItem] <;> ptime

variable (pads : PadsOn e T idx) (runs : HasRuns e X W Jx cap) (hW : Unif.Listed e W) (hJx : Unif.Listed e Jx)
  (few : ∀ a, Fintype.card (Item (T a) (W a)) ≤ cap a)
include pads runs hW hJx few

/-- The rows with the base D and the cuts S are those of a program with the base D ∪ Sg, glued along Sg. -/
theorem rowsPlain {D Sg : ∀ a, Finset (X a)} {S : ∀ a, RowName (T a) (W a) (Jx a) → Finset (X a)} (hD : PTime e D)
    (hSg : PTime e Sg) (hS : PTime e S) (disjoint : ∀ a, Disjoint (D a) (Sg a)) (hI : Unif.Listed e I)
    (card : ∀ a, Fintype.card (I a) ≤ 2 ^ idx a) :
    RowsPlain e (fun a => rows (T a) (W a) (Jx a) (D a) (Sg a) (S a)) I := by
  have ⟨hZ, hT, _, _, _⟩ := pads
  have := listed_coordinates hZ
  have items : PTime e fun a => itemWin (T a) (D a ∪ Sg a) fun p y => S a (.inl (p, y)) := by
    unfold itemWin
    ptime
  obtain ⟨rank, v₀, hrank, hv, hard⟩ := runs .refl _ (fun _ i => i.1) items (by ptime) few
  have gates : Unif.Listed e fun a => (wiring (Item (T a) (W a)) (rank a)).Gate := items.listed.prod hJx
  let cuts (a) (u : (wiring (Item (T a) (W a)) (rank a)).Wire (W a)) (y : (T a).Node) := S a (u.map (·, y) (·, y))
  have hcuts : PTime e cuts := by
    unfold cuts Sum.map Function.comp
    ptime
  have windows : PTime e fun a => wireRows (T a) (wiring _ (rank a)) (D a ∪ Sg a) (cuts a) :=
    ptime_wireRows hZ hT hW (by dsimp only; ptime) (hD.union hSg) hcuts items
  have shown := hard.rowsShown (S := cuts) hv pads hW hI card (by dsimp only; ptime) hcuts.unlam windows
  have sub (a) := WeakPrfs.subset_wireRows (D := D a ∪ Sg a) (cuts a)
  have glued := shown.glued Sg (fun _ => Finset.subset_union_right)
    (fun a y => Finset.subset_union_right.trans ((sub a).1 y))
    (fun a _ => Finset.subset_union_right.trans ((sub a).2.1 _))
    (fun a m => Finset.subset_union_right.trans ((sub a).2.2 m)) hZ hI (by ptime) windows hSg
  have names : PTime e fun a y => (Equiv.sumProdDistrib (W a × W a) (Item (T a) (W a) × Jx a) (T a).Node).symm y :=
    PTime.congr
      (f := fun a (y : RowName (T a) (W a) (Jx a)) => y.elim (fun i => (.inl i.1, i.2)) fun g => (.inr g.1, g.2))
      (by ptime) fun _ => funext fun y => by cases y <;> rfl
  exact glued.rename _ names fun a => rows_eq_erase (T a) (rank a) (disjoint a) (S a)

/-- **Rows** (Proposition 17.8). Given secure pads on a tree and hard runs, all computed rows on the tree look uniform,
with common factors that an algorithm can draw. -/
theorem treeRows : TreeRows e T W Jx idx := by
  intro α₁ _ e₁ φ hφ D Sg S hD hSg hS disjoint α₂ _ e₂ ψ hψ I _ _ E hE card inside
  have both := hψ.trans hφ
  have plain := rowsPlain (pads.pull both) (runs.pull both) (hW.pull _ both.code) (hJx.pull _ both.code)
    (fun _ => few _) (hD.pull _ hψ.code) (hSg.pull _ hψ.code) (hS.pull _ hψ.code) (fun _ => disjoint _) hE.listed card
  exact plain.blind inside (pads.pull both).points hE

end NoAdvice
