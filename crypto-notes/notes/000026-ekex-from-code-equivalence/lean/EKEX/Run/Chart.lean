import EKEX.Run.Lifts

/-! # Headers and bodies

The code with a given header and body is a lift of the header, and the body lists exactly the free entries of the two matrices
of that lift. -/

noncomputable section
namespace EKEX.Chart
open Matrix hiding vec vec_add vec_smul
open Run Finset
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {R g : ℕ} (Z : Code p (Fin R)) (body : ℕ → ZMod p)

def splitAt (card : Fintype.card I = R + 2 * g) (i : I) : (Fin g × Bool) ⊕ Fin R :=
  if h : position i < R then .inr ⟨position i, h⟩ else
    .inl (⟨(position i - R) / 2, by have := Coordinates.position_lt i; omega⟩, decide ((position i - R) % 2 = 1))

theorem splitAt_bijective (card : Fintype.card I = R + 2 * g) : Function.Bijective (splitAt card) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => Coordinates.position_injective ?_, by simp; omega⟩
  unfold splitAt at h
  split_ifs at h <;> simp at h <;> omega

/-- The first `R` coordinates, and then `g` pairs. -/
def split (card : Fintype.card I = R + 2 * g) : I ≃ (Fin g × Bool) ⊕ Fin R := .ofBijective _ (splitAt_bijective card)

def matrices (g : ℕ) : Shear p (Fin R) (Fin g) := (of fun i => y Z body i, of fun i j => x Z body i j)

theorem vector_eq (card : Fintype.card I = R + 2 * g) (u : Fin R → ZMod p) (a a' : ℕ → ZMod p) :
    vector u a a' = vec u (fun j : Fin g => a j) (fun j => a' j) ∘ split card := by
  ext i
  show _ = vec _ _ _ (splitAt card i)
  simp only [vector, splitAt]
  split_ifs with first even
  · rfl
  · simp [vec, even]
  · simp [vec, Nat.mod_two_ne_zero.1 even]

theorem code_eq (card : Fintype.card I = R + 2 * g) :
    code Z body I g = (lift Z (matrices Z body g)).restrict (split card) := by
  have single (i : Fin g) : (fun j : Fin g => (Pi.single i.1 1 : ℕ → ZMod p) j) = Pi.single i 1 := by
    ext j; simp [Pi.single_apply, Fin.ext_iff]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 (Rows.lift_le (fun i => ?_) fun u hu => ?_))
  · rintro _ (⟨i, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨_, rows_lift i, by simp only [vector_eq card, single]; rfl⟩
    · exact ⟨_, lift_mem hu, (vector_eq card u (fun j => -(y Z body j ⬝ᵥ u)) 0).symm⟩
  · exact Submodule.subset_span (.inl ⟨i, by simp only [vector_eq card, single]; rfl⟩)
  · exact Submodule.subset_span (.inr ⟨u, hu, vector_eq card ..⟩)

theorem reduced_matrices : Reduced Z (matrices Z body g) := by
  have half := mul_inv_cancel₀ (two_ne_zero (α := ZMod p))
  refine ⟨fun i j => ?_, fun i j pivot => ite_eq_right pivot⟩
  show x Z body i j + x Z body j i + y Z body i ⬝ᵥ y Z body j = 0
  rcases Nat.lt_trichotomy i j with h | h | h
  · rw [x, x, ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_left h]; ring
  · rw [h, x, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; linear_combination -(y Z body j ⬝ᵥ y Z body j) * half
  · rw [x, x, ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_left h, dotProduct_comm]; ring

/-- The entries of a body: in row `i`, the non-pivot entries of `y i`, and `x i j` for `j < i`. -/
abbrev Slot (R g : ℕ) : Type := {s : Fin g × (Fin (R - 24) ⊕ Fin g) // ∀ j, s.2 = .inr j → j < s.1}

def Slot.place (s : Slot R g) : ℕ := start R s.1.1 + s.1.2.elim Fin.val fun j : Fin g => R - 24 + j.1

theorem start_succ (i : ℕ) : start R (i + 1) = start R i + (R - 24) + i := by
  simp only [start, ← sum_range_id, sum_range_succ]; ring

theorem Slot.place_lt (s : Slot R g) {i : ℕ} (h : s.1.1 < i) : s.place < start R i := by
  refine lt_of_lt_of_le ?_ (monotone_nat_of_le_succ (f := start R) (fun i => by rw [start_succ]; omega) h)
  obtain ⟨⟨i, m | j⟩, low⟩ := s <;> simp only [Slot.place, Nat.succ_eq_add_one, start_succ, Sum.elim_inl, Sum.elim_inr]
  · omega
  · have : j < i := low j rfl
    omega

theorem Slot.place_injective : Function.Injective (Slot.place (R := R) (g := g)) := by
  have row (s s' : Slot R g) (e : s.place = s'.place) : s'.1.1 ≤ s.1.1 :=
    not_lt.1 fun lt => (s.place_lt lt).not_ge (e ▸ Nat.le_add_right ..)
  intro s s' e
  have := le_antisymm (row s s' e) (row s' s e.symm)
  obtain ⟨⟨i, a⟩, _⟩ := s
  obtain ⟨⟨i', a'⟩, _⟩ := s'
  obtain rfl : i' = i := this
  rcases a with m | j <;> rcases a' with m' | j' <;> simp [Slot.place] at e ⊢ <;> omega

/-- How many coordinates before `k` are not pivots. -/
def rank (k : Fin R) : ℕ := #{j | j < k ∧ echelon Z j j = 0}

/-- The matrix that lists the non-pivot entries of a vector. -/
def selection : Matrix (Fin (R - 24)) (Fin R) (ZMod p) := of fun m k => if echelon Z k k = 0 ∧ rank Z k = m then 1 else 0

/-- The entries of the body of a lift. -/
def entries (t : Shear p (Fin R) (Fin g)) (s : Slot R g) : ZMod p := s.1.2.elim (selection Z *ᵥ t.1 s.1.1) (t.2 s.1.1)

variable {Z body}

theorem rank_bijective (dim : Z.dim = 24) :
    ∃ e : {k // echelon Z k k = 0} ≃ Fin (R - 24), ∀ k, (e k : ℕ) = rank Z k := by
  have card : #{k | echelon Z k k = 0} = R - 24 := by
    have sum := card_filter_add_card_filter_not (s := univ) fun k => echelon Z k k = 0
    rw [card_pivots, dim, card_univ, Fintype.card_fin] at sum
    omega
  have lt (k : {k // echelon Z k k = 0}) (s : Finset (Fin R)) (h : ∀ j, j ≤ k.1 → echelon Z j j = 0 → j ∈ s) : rank Z k < #s :=
    card_lt_card ⟨fun j hj => h j (mem_filter.1 hj).2.1.le (mem_filter.1 hj).2.2,
      fun sub => lt_irrefl _ (mem_filter.1 (sub (h k le_rfl k.2))).2.1⟩
  let f (k : {k // echelon Z k k = 0}) : Fin (R - 24) := ⟨rank Z k, card ▸ lt k _ (by simp +contextual)⟩
  have mono : StrictMono f := fun k k' h => lt k _ fun j le zero => mem_filter.2 ⟨mem_univ _, le.trans_lt h, zero⟩
  exact ⟨.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2
    ⟨mono.injective, by rw [Fintype.card_subtype, card, Fintype.card_fin]⟩), fun _ => rfl⟩

/-- **A lift has exactly one body.** -/
theorem matrices_eq_iff (dim : Z.dim = 24) {t : Shear p (Fin R) (Fin g)} (ht : Reduced Z t) :
    matrices Z body g = t ↔ body ∘ Slot.place = entries Z t := by
  obtain ⟨e, he⟩ := rank_bijective dim
  have select (v : Fin R → ZMod p) (k) : (selection Z *ᵥ v) (e k) = v k := by
    have (j : Fin R) : echelon Z j j = 0 ∧ rank Z j = e k ↔ j = k :=
      ⟨fun h => congrArg Subtype.val (e.injective (Fin.ext ((he ⟨j, h.1⟩).trans h.2))), fun h => h ▸ ⟨k.2, (he k).symm⟩⟩
    simp [selection, mulVec, dotProduct, this]
  have read : body ∘ Slot.place = entries Z (matrices Z body g) := by
    ext ⟨⟨i, m | j⟩, low⟩
    · obtain ⟨k, rfl⟩ := e.surjective m
      exact ((select _ k).trans ((ite_eq_left k.2).trans (congrArg (fun m => body (start R i + m)) (he k).symm))).symm
    · exact ((ite_eq_left (low j rfl)).trans (congrArg body (add_assoc ..))).symm
  rw [read]
  have hs := reduced_matrices (g := g) Z body
  generalize matrices Z body g = s at hs
  refine ⟨congrArg _, fun same => ?_⟩
  have first : s.1 = t.1 := Matrix.ext fun i k => by
    by_cases h : echelon Z k k = 0
    · exact (select _ ⟨k, h⟩).symm.trans ((congrFun same ⟨(i, .inl (e ⟨k, h⟩)), nofun⟩).trans (select _ _))
    · rw [hs.2 i k h, ht.2 i k h]
  have low (i j : Fin g) (h : j < i) : s.2 i j = t.2 i j := congrFun same ⟨(i, .inr j), by rintro _ ⟨⟩; exact h⟩
  refine Prod.ext first (Matrix.ext fun i j => ?_)
  have skew := hs.1 i j
  rw [first] at skew
  rcases lt_trichotomy i j with h | rfl | h
  · linear_combination skew - ht.1 i j - low j i h
  · exact mul_left_cancel₀ two_ne_zero (by linear_combination skew - ht.1 i i)
  · exact low i j h

/-- The change to the basis in which the l' come first and the l last. -/
def rebase : (Fin g ⊕ Fin R ⊕ Fin g → ZMod p) →ₗ[ZMod p] (Fin g × Bool) ⊕ Fin R → ZMod p where
  toFun v := vec (v ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr) (v ∘ Sum.inl)
  map_add' _ _ := by rw [vec_add]; rfl
  map_smul' c _ := by rw [vec_smul]; rfl

/-- The two matrices of a code, read from its echelon basis after that change. -/
def matricesOf (Y : Code p ((Fin g × Bool) ⊕ Fin R)) : Shear p (Fin R) (Fin g) :=
  let E := echelon (Submodule.comap rebase Y)
  (of fun i k => E (.inl i) (.inr (.inl k)), of fun i j => E (.inl i) (.inr (.inr j)))

theorem matricesOf_lift {k : ℕ} (hZ : SelfOrthogonal k Z) {t : Shear p (Fin R) (Fin g)} (ht : Reduced Z t) :
    matricesOf (lift Z t) = t := by
  have row (i : Fin g) := echelon_extends (L := Submodule.comap rebase (lift Z t)) (α := Pi.single i 1)
    (y := Sum.elim (t.1 i) (t.2 i)) (rows_lift i) fun c j (mem : vec (c ∘ Sum.inl) (c ∘ Sum.inr) 0 ∈ lift Z t) leads => by
      rcases j with j | j
      · exact ht.2 i j (echelon_pivot_iff.2
          ⟨c ∘ Sum.inl, reduce_lift (Z := Z) (t := t) ▸ ⟨_, mem⟩, leads.1, fun i lt => leads.2 (.inl i) (by simpa using lt)⟩)
      · have zero : c ∘ Sum.inl = 0 := funext fun i => leads.2 (.inl i) (position_inl_lt_inr i j)
        have := congrFun (rows_lift.along (selfOrthogonal_lift hZ ht.1).1 mem) j
        exact absurd (by simpa [zero] using this) leads.1
  simp only [single_one_vecMul] at row
  exact Prod.ext (Matrix.ext fun i k => congrFun (row i) (.inl k)) (Matrix.ext fun i j => congrFun (row i) (.inr j))

end EKEX.Chart
