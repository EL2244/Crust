import NoAdvice.Tools.RowColumns

/-! # Rows look uniform beside their columns

The reduction adds a uniform vector to the column of the hidden bit, and a random combination of the columns to the
constant terms. If its guess of the hidden bit is right, the vector cancels and the result is a sample of the rows. If
not, the result is uniform. This is Proposition 17.6, in the one case in which Proposition 17.8 uses it. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical Print
open WeakPrfs (columns)
reuse Pke.Keys.Columns in ThreeXors.IndependentFactors.Rows.HidingByRandomCombinations :
  mask mask_add masked masked_eq masked_one

/-! ## The reduction and its distributions -/
section Exact
variable {X W I : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype I] {T : PadTree X} {w : Wiring (Item T W)}
  {D : Finset X} {S : w.Wire W → T.Node → Finset X} {Z : ℕ} (p : Pads T (fun _ : w.Wire W => D) S Unit I Z 0 1)
  (v₀ : W)

variable (I D S) in
/-- A vector for the column of the bit v₀, and the coefficients of a combination of the columns. -/
abbrev Combination : Type := (columns I v₀ D S).space × (columns I v₀ D S).coeffs

/-- Takes columns and one further vector y. Adds the vector of q to the column of v₀, and adds to y the combination of
the columns, and the vector of q as well if t = 1. -/
def addCombination (t : F2) (y : (w.Wire W → I → Table X) × (I → Table X)) (q : Combination I D S v₀) :
    (w.Wire W → I → Table X) × (I → Table X) :=
  mask (.inl (v₀, v₀)) t q.2.1 q.1.1 y

variable (I D S) in
/-- The coins of the reduction: those of the forms, and a combination. -/
abbrev OutputCoins : Type := ((Common D S × Own I D S) × AllKeys I w D) × Combination I D S v₀

/-- The output of the reduction, when it is shown z and guesses that the bit v₀ is b. -/
def rowOutput (θ : OutputCoins I D S v₀) (z : w.Coef X W × (Item T W → F2 × F2 → Table X)) (b : F2) :
    (w.Wire W → I → Table X) × (I → Table X) :=
  addCombination v₀ b (fun u i => coinForms p θ.1 z i (some u), fun i => coinForms p θ.1 z i none) θ.2

/-- The output for uniform columns and an independent sample of the rows. -/
def idealOutput (t : F2) : Law ((w.Wire W → I → Table X) × (I → Table X)) :=
  ((unifOn (.pi Set.univ fun _ => .pi Set.univ fun _ => Bl D)).prod (law (sample p))).bind
    fun y => law (addCombination (D := D) (S := S) v₀ t y)

theorem idealOutput_eq (t : F2) : idealOutput p v₀ t = masked (columns I v₀ D S) (law (sample p)) t := by
  have swap {A Ω B : Type} [Finite Ω] [Nonempty Ω] (μ : Law A) (f : A → Ω → B) :
      (μ.bind fun y => law (f y)) = (unif Ω).bind fun q => μ.map (f · q) :=
    ((unif Ω).bind_comm μ fun q y => .pure (f y q)).symm
  rw [idealOutput, swap, masked]
  exact Law.bind_congr _ fun q => congrArg₂ Law.map (congrArg (Law.prod · _) rfl) rfl

/-- The random coefficients absorb the values of the wires. So the output depends only on the columns, on the value of
the forms, and on the error t of the guess. -/
theorem law_rowOutput {r : Run w X W} (runs : IsRun (itemWin T D fun v => S (.inl v)) r) (t : F2) :
    (law fun q : Idle D S × OutputCoins I D S v₀ => rowOutput p v₀ q.2 (shownOfRun (·.1) r q.1) (r.2.1 v₀ + t)) =
    (law fun x : Idle D S × (Common D S × Own I D S) × AllKeys I w D =>
      Form.view r.2.2.1 (coinForms p x.2 (shownOfRun (·.1) r x.1))).bind
        fun y => law (addCombination (D := D) (S := S) v₀ t y) := by
  have main : r.2.2.1 (.inl (v₀, v₀)) = r.2.1 v₀ • (1 : Table X) :=
    (runs.input _).trans (funext fun _ => by rcases F2.eq_zero_or_one (r.2.1 v₀) with h | h <;> simp [h])
  rw [← law_equiv (Equiv.prodAssoc ..), law_prod, law_bind]
  refine Law.bind_congr _ fun x => ?_
  rw [← law_comp (law_add_right ((0, ⟨r.2.2.1, fun u _ => runs.val_mem u⟩) : Combination I D S v₀))]
  refine law_congr fun q => ?_
  simp only [rowOutput, addCombination, Equiv.prodAssoc_apply, Prod.fst_add, Prod.snd_add, add_zero, Submodule.coe_add]
  rw [mask_add main, add_add_cancel_left, Form.view_eq]

theorem law_ranges :
    (law fun (t : w.Wire W → I → Bl D) u i => (t u i : Table X)) = unifOn (columns I v₀ D S).ranges :=
  (law_pi_congr fun _ => unifOn_pi fun _ : I => Bl D).trans (unifOn_pi _)

/-- With uniform columns, a right guess gives the rows beside their own factors at the columns. -/
theorem law_rightGuess :
    (law fun q : (w.Wire W → I → Bl D) ×
        (((W × W → T.Key) × Common D S) × ∀ u, Bl ((wireRows T w D S).common (.inr u))) × Own I D S =>
      (fun u i => (q.1 u i : Table X),
        fun i => sample p (q.2.1.1, q.2.2) i + ∑ u, (q.2.1.2 u : Table X) * (q.1 u i : Table X))) =
    idealOutput p v₀ 0 := by
  simp only [idealOutput_eq, masked_eq, zero_smul, add_zero, Law.map_const]
  rw [← law_ranges, ← unifOn_pi, law_prod, law_bind]
  refine Law.bind_congr _ fun t => ?_
  rw [law_right_comm, law_prod, law_bind]
  refine Law.bind_congr _ fun x => law_congr fun γ => Prod.ext rfl (funext fun i => ?_)
  simp only [comb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A wrong guess gives uniform tables. -/
theorem law_wrongGuess :
    (law fun q : (w.Wire W → I → Bl D) × (I → Bl D) => (fun u i => (q.1 u i : Table X), fun i => (q.2 i : Table X))) =
    idealOutput p v₀ 1 := by
  have mem (x) : sample p x ∈ (columns I v₀ D S).space := fun i _ => sample_mem p x i
  rw [idealOutput_eq, masked_one (by rw [pr_law]; simp [mem, Law.pr]), ← law_ranges, WeakPrfs.columns, ← unifOn_pi,
    ← law_pair]

end Exact

/-! ## The reduction is an algorithm -/

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X W I Name Col Mask : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)] [∀ a, Coded (Col a)] [∀ a, Fintype (Col a)]
  [∀ a, Fintype (Mask a)]

/-- Common factors A can be drawn with which the rows look uniform, even beside their own factors at the columns. The
paper says *strongly pseudorandom*. -/
def RowsShown (e : α → Unif.Tree) (G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)) (I : α → Type) [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] : Prop :=
  ∃ (Ω : α → Type) (_ : ∀ a, Coded (Ω a)) (_ : ∀ a, Finite (Ω a)) (_ : ∀ a, Nonempty (Ω a))
    (A : ∀ a, Ω a → Name a → Table (X a)), Coins e Ω ∧ PTime (ext e Ω) (fun p => A p.1 p.2) ∧
    (∀ a ω y, A a ω y ∈ Bl ((G a).common (.inl y))) ∧
    Secure e (fun a => law fun p : (Col a → I a → Bl (G a).base) × (Ω a × ∀ w, Bl ((G a).common (.inr w))) ×
        (I a → ∀ m, Bl ((G a).mask m)) × (I a → ∀ y, Bl ((G a).own (.inl y))) =>
      (fun w i => (p.1 w i : Table (X a)), fun i => ∑ m, (p.2.2.1 i m : Table (X a)) +
        ∑ y, (p.2.2.2 i y : Table (X a)) * A a p.2.1.1 y + ∑ w, (p.2.1.2 w : Table (X a)) * (p.1 w i : Table (X a))))
      fun a => law fun p : (Col a → I a → Bl (G a).base) × (I a → Bl (G a).base) =>
        (fun w i => (p.1 w i : Table (X a)), fun i => (p.2 i : Table (X a)))

variable {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {w : ∀ a, Wiring (Item (T a) (W a))} [∀ a, Coded (w a).Gate]
  {D : ∀ a, Finset (X a)} {S : ∀ a, (w a).Wire (W a) → (T a).Node → Finset (X a)} {Z idx : α → ℕ} {v₀ : ∀ a, W a}
  {p : ∀ a, Pads (T a) (fun _ : (w a).Wire (W a) => D a) (S a) Unit (I a) (Z a) 0 1}

omit [HasInput α] in
/-- An algorithm can draw the vector and the combination. -/
theorem URowPads.combination (h : URowPads e p) : Coins e fun a => Combination (I a) (D a) (S a) (v₀ a) :=
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  h.column.prod (.subspace (.pi (by ptime) (by ptime) (by dsimp only [WeakPrfs.columns]; ptime)) (by ptime))

omit [HasInput α] in
theorem URowPads.added {t : α → F2} {y : ∀ a, ((w a).Wire (W a) → I a → Table (X a)) × (I a → Table (X a))}
    {q : ∀ a, Combination (I a) (D a) (S a) (v₀ a)} (h : URowPads e p) (hv : PTime e v₀) (ht : PTime e t)
    (hy : PTime e y) (hq : PTime e q) : PTime e fun a => addCombination (v₀ a) (t a) (y a) (q a) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  unfold NoAdvice.addCombination mask comb
  ptime

variable (hard : HardRuns e w (fun a => itemWin (T a) (D a) fun v => S a (.inl v)) (fun _ i => i.1) v₀)
  (hv : PTime e v₀)
include hard hv

/-- Since the hidden bit is unpredictable, the outputs for a right and for a wrong guess look alike. -/
theorem HardRuns.guesses (h : URowPads e p) (hides : FillsHide e p) :
    Secure e (fun a => idealOutput (p a) (v₀ a) 0) fun a => idealOutput (p a) (v₀ a) 1 := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  refine hard.secure (fun a => rowOutput (p a) (v₀ a)) (fun a => idealOutput (p a) (v₀ a))
    (.prod (by ptime) h.combination)
    ((h.pull _ (ptree_ext.pull _ ptree_ext)).added (by ptime) (by ptime) (by ptime) (by ptime)) fun t => ?_
  -- On every run the columns look uniform.
  have run := (Extends.val (e := ext e fun a => Run (w a) (X a) (W a))
    (c := fun r => IsRun (itemWin (T r.1) (D r.1) fun v => S r.1 (.inl v)) r.2)).trans .fst
  have near := (hides.along run).columns (h.pull _ run.code) (PTime.var.pull _ ptree_sub) fun r => r.2
  have combined := near.random_map (fun r => addCombination (D := D r.1.1) (S := S r.1.1) (v₀ r.1.1) t)
    (h.pull _ run.code).combination
    (((h.pull _ run.code).pull _ (ptree_ext.pull _ ptree_ext)).added (by ptime) (.const t) .var PTime.var.weaken)
  exact combined.congr (fun r => law_rowOutput (p r.1.1) (v₀ r.1.1) r.2 t) fun _ => rfl

/-- **The rows of one program** look uniform beside their columns, given pads and hard runs. -/
theorem HardRuns.rowsShown (pads : PadsOn e T idx) (hW : Unif.Listed e W) (hI : Unif.Listed e I)
    (few : ∀ a, Fintype.card (I a) ≤ 2 ^ idx a) (rank : PTime e fun a => (w a).rank)
    (hS : PTime (ext e fun a => (w a).Wire (W a)) fun u => S u.1 u.2)
    (windows : PTime e fun a => wireRows (T a) (w a) (D a) (S a)) :
    RowsShown e (fun a => wireRows (T a) (w a) (D a) (S a)) I := by
  have ⟨hZ, hT, hlen, _, _⟩ := pads
  have hD : PTime e D := ptime_rowsBase windows
  have gates := rank.listed
  obtain ⟨Z, p, hp, hides⟩ := pads.array (fun a (_ : (w a).Wire (W a)) => D a) S hD.weaken hS (.const Unit) hI
    (fun _ => Fintype.card_unit_le Nat.one_le_two_pow) few
  have fills : FillsHide e p := (hides.map fun _ t i => t ((), i)).congr (fun _ => rfl) fun u => by
    rw [← unifOn_pi, ← law_comp (law_restrict (e := fun i : I u.1 => ((), i)) fun _ _ h => (Prod.mk.inj h).2)]
    rfl
  have near := hard.guesses hv ⟨hZ, hT, hlen, hW, hI, gates, rank, hD, windows, hp, by unfold itemWin; ptime⟩ fills
  exact ⟨fun a => (W a × W a → (T a).Key) × Common (D a) (S a), inferInstance, inferInstance, inferInstance,
    fun a ω => common (p a) ω.1 fun y => ω.2 y, by ptime, by unfold common; ptime, fun a ω => common_mem (p a) ω.1 ω.2,
    near.congr (fun a => law_rightGuess (p a) (v₀ a)) fun a => law_wrongGuess (p a) (v₀ a)⟩

end NoAdvice
