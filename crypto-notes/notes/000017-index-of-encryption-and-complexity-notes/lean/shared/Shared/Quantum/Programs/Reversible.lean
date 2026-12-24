import Shared.Quantum.Programs.Reads
import Shared.Quantum.Programs.Recodes

/-! # Classical functions inside quantum circuits

To write `f x` into a register that holds a constant `a₀`, we apply the transposition of `a₀` and `f x`. Unlike a bitwise sum, it
maps values of the register to values of the register. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
open scoped Kronecker
variable {α β A A' X Y ι : Type} [Register α] [Register β] [Register A] [Register A'] [Register X] [Register Y]
  [Fintype ι] [DecidableEq ι] {c : ℝ} {s s' : ℕ}

/-- The register `α` with some of its bits inverted, so that `a₀` is blank. -/
@[ext] structure Shifted (a₀ : α) : Type where
  val : α

@[simps] def Shifted.equiv (a₀ : α) : Shifted a₀ ≃ α := ⟨Shifted.val, Shifted.mk, fun _ => rfl, fun _ => rfl⟩

instance (a₀ : α) : Bits (Shifted a₀) := ⟨Idx α, fun j a => bit j a.val + bit j a₀⟩

instance (a₀ : α) : Register (Shifted a₀) where
  toFintype := .ofEquiv α (Shifted.equiv a₀).symm
  toDecidableEq := Classical.decEq _
  toNonempty := ⟨⟨a₀⟩⟩
  toFaithful := ⟨fun _ _ h => Shifted.ext (Faithful.inj (funext fun j => add_right_cancel (b := bit j a₀) (congrFun h j)))⟩

theorem Shifted.qubits_eq {a₀ : α} (a : Shifted a₀) (j : Idx α) : qubits a j = (qubits a.val j ^^ qubits a₀ j) :=
  (by decide : ∀ x y : F2, F2.toBool (x + y) = (F2.toBool x ^^ F2.toBool y)) _ _

theorem Shifted.blank (a₀ : α) : Blank (⟨a₀⟩ : Shifted a₀) :=
  fun j => (qubits_eq (⟨a₀⟩ : Shifted a₀) j).trans (Bool.xor_self (qubits a₀ j))

variable [Model]

theorem Shifted.runs (a₀ : α) : Runs (len α) fun _ => basisMap (Shifted.equiv a₀) := by
  have spare (x : Shifted a₀ → Idx α → Bool) : Recodes 0 x fun a => Sum.elim (fun _ : Bool => false) (x a) :=
    .padding .inr (fun _ _ => rfl) fun | _, .inl _, _ => rfl | _, .inr j, h => (h ⟨j, rfl⟩).elim
  have flip := Recodes.xorInto (fun _ (_ : Bool) => false) (fun a : Shifted a₀ => qubits a.val) (fun _ => qubits a₀)
    fun j => ⟨true, true, fun _ _ => qubits a₀ j, fun _ => rfl⟩
  simp only [← qubits_eq] at flip
  exact Recodes.runs ((((spare _).trans flip).trans (spare _).symm).symm.mono (by simp [card_idx]))

theorem creates_ket (a : α) : Creates (len α) (ket a) := by
  have := (Shifted.blank a).creates.andThen (Shifted.runs a)
  rwa [basisMap_mulVec_ket, zero_add] at this

/-- Registers that start and end at constants can be left out of the description. -/
theorem Runs.hide_const {U : Oracle → Matrix (β × A') (α × A) ℂ} {V : Oracle → Matrix β α ℂ} (h : Runs c U) (a₀ : A) (a₀' : A')
    (e : ∀ H b a' a, U H (b, a') (a, a₀) = if a' = a₀' then V H b a else 0) : Runs (c + len A + len A') V := by
  refine ((((runs_one.kronecker (Shifted.runs a₀)).andThen h).andThen (runs_one.kronecker (Shifted.runs a₀').symm)).hide
    (Shifted.blank a₀) (Shifted.blank a₀') fun H b a' a => ?_).mono (by linarith)
  simp [mul_apply, Fintype.sum_prod_type, one_apply, basisMap_apply, Shifted.ext_iff, e]

/-- A permutation that changes only the bits in `T`: write the new bits, and erase the old ones. -/
theorem runs_perm {e : α ≃ α} (he : HasCirc e s) (he' : HasCirc e.symm s') (T : Finset (Idx α))
    (hT : ∀ i ∉ T, ∀ a, bit i (e a) = bit i a) : Runs (2 * (s + s') + 4 * T.card) fun _ => basisMap e := by
  classical
  obtain ⟨ι, _, _, U, u, v, hU, eq⟩ := Recodes.append he' (Subtype.val : T → _)
  have erase : Recodes _ (fun a => qubits (e a)) fun a => Sum.elim (qubits (e a)) fun k : T => qubits a k :=
    ⟨ι, _, _, U, u, v, hU, fun a => by simpa only [e.symm_apply_apply] using eq (e a)⟩
  let w : Idx α ⊕ T → Idx α ⊕ T := Sum.elim (fun j => if h : j ∈ T then .inr ⟨j, h⟩ else .inl j) fun j => .inl j
  have hw : Involutive w := by
    rintro (j | j)
    · by_cases h : j ∈ T <;> simp [w, h]
    · simp [w]
  refine Recodes.runs ((((Recodes.append he (Subtype.val : T → _)).trans (.rename hw.toPerm ?_)).trans erase.symm).mono ?_)
  · change ∀ a j, Sum.elim (qubits (e a)) (fun k : T => qubits a k) (w j) = _
    rintro a (j | j)
    · by_cases h : j ∈ T <;> simp [w, h, qubits, hT]
    · rfl
  · simp only [Fintype.card_coe]
    linarith [T.card.cast_nonneg (α := ℝ)]

theorem reads_perm {σ : X → α ≃ α} (h : HasCirc (fun p : X × α => σ p.1 p.2) s)
    (h' : HasCirc (fun p : X × α => (σ p.1).symm p.2) s') :
    Reads (2 * (s + s') + 4 * len α) fun _ x => basisMap (σ x) := by
  have fst : HasCirc (fun p : X × α => p.1) 0 := IsProj.hasCirc (by fun_prop)
  let T : Finset (Idx X ⊕ Idx α) := Finset.univ.map .inr
  have card : T.card = len α := by simp [T, card_idx]
  refine ((runs_perm (e := Equiv.prodShear (.refl X) σ) (fst.prodMk h) (fst.prodMk h') T ?_).mono ?_).congr fun _ => ?_
  · rintro (j | j) hj a
    exacts [rfl, (hj (Finset.mem_map_of_mem Embedding.inr (Finset.mem_univ j))).elim]
  · rw [← card, zero_add, zero_add]
  · ext ⟨x, a⟩ ⟨x', a'⟩
    by_cases h : x = x' <;> simp [controlled_apply, basisMap_apply, Equiv.prodShear, h]

theorem reads_swap {f : X → α} (hf : HasCirc f s) (a₀ : α) :
    Reads (4 * s + 44 * len α) fun _ x => basisMap (Equiv.swap a₀ (f x)) := by
  have old : HasCirc (fun p : (X × α) × α => p.1.2) 0 := IsProj.hasCirc (by fun_prop)
  have new : HasCirc (fun p : (X × α) × α => p.2) 0 := IsProj.hasCirc (by fun_prop)
  have const : HasCirc (fun _ : (X × α) × α => a₀) 0 := IsProj.hasCirc (by fun_prop)
  have h : HasCirc (fun p : X × α => Equiv.swap a₀ (f p.1) p.2) (s + 10 * len α) :=
    ((hf.comp_proj (f := Prod.fst) (by fun_prop)).share
      ((old.decideEq const).ifThenElse new ((old.decideEq new).ifThenElse const old))).mono (by omega)
  exact (reads_perm (σ := fun x => Equiv.swap a₀ (f x)) h h).mono (by push_cast; linarith)

/-- An injection runs in place: write the image, and erase the argument. -/
theorem runs_injection {f : α → β} {g : β → α} (hf : HasCirc f s) (hg : HasCirc g s') (h : ∀ a, g (f a) = a) :
    Runs (4 * (s + s') + 2 ^ 6 * (len α + len β)) fun _ => basisMap f := by
  obtain ⟨a₀⟩ : Nonempty α := inferInstance
  obtain ⟨b₀⟩ : Nonempty β := inferInstance
  refine ((Runs.andThen (Runs.rewire (reads_swap hf b₀) .comm .refl) (reads_swap hg a₀)).hide_const b₀ a₀
    fun H b a' a => ?_).mono (by linarith [(len α).cast_nonneg (α := ℝ), (len β).cast_nonneg (α := ℝ)])
  rw [mul_apply, Fintype.sum_eq_single (f a, a)]
  · by_cases hb : b = f a <;> simp [controlled_apply, basisMap_apply, hb, h]
  · rintro ⟨y, x⟩ hx
    by_cases h : x = a <;> simp_all [controlled_apply, basisMap_apply]

/-- Copies the register that is read. -/
theorem reads_copy : Reads (2 ^ 8 * len X) fun _ (x : X) => (basisMap fun _ => x : Matrix X Unit ℂ) := by
  refine ((runs_injection (s := 0) (s' := 0) (f := fun p : X × Unit => (p.1, p.1)) (g := fun p => (p.1, ()))
    (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop)) fun _ => rfl).mono ?_).congr fun _ => ?_
  · rw [len_prod, len_prod, len_unit]
    push_cast; linarith [(len X).cast_nonneg (α := ℝ)]
  · ext ⟨x, y⟩ ⟨x', _⟩
    by_cases h : x = x' <;> simp [controlled_apply, basisMap_apply, h]

/-- To read `f y`, compute it, read it and erase it. -/
theorem Reads.comap {V : Oracle → X → Matrix β α ℂ} (h : Reads c V) {f : Y → X} (hf : HasCirc f s) :
    Reads (c + 8 * s + 2 ^ 7 * len X) fun H y => V H (f y) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have load := reads_swap hf x₀
  have all := ((runs_one.reads.kronecker load).andThen (Runs.rewire h .comm .comm).reads).andThen
    (runs_one.reads.kronecker load)
  refine ((Runs.rewire all .assoc .assoc).hide_const x₀ x₀ ?_).mono (by linarith [(len X).cast_nonneg (α := ℝ)])
  rintro H ⟨y, b⟩ x ⟨y', a⟩
  by_cases hy : y = y'
  · simp [controlled_apply, mul_apply, Fintype.sum_prod_type, one_apply, basisMap_apply, hy]
  · simp [controlled_apply, hy]

/-- Exchanges register `i₀` with the register that the control names, at one gate for each bit. -/
theorem reads_exchange (i₀ : ι) : letI : Nonempty ι := ⟨i₀⟩
    Reads (Fintype.card ι * len α) fun _ (i : Hot ι) => basisMap fun x : ι → α => x ∘ Equiv.swap i₀ (show ι from i) := by
  let : Nonempty ι := ⟨i₀⟩
  let := Classical.decEq (Idx α)
  let name : Hot ι → ι := id
  have hot (h : Hot ι) (i : ι) : qubits h i = decide (name h = i) := by
    by_cases e : name h = i
    · exact (congrArg F2.toBool (ite_eq_left e)).trans (decide_eq_true e).symm
    · exact (congrArg F2.toBool (ite_eq_right e)).trans (decide_eq_false e).symm
  let after (s : Finset (ι × Idx α)) (p : Hot ι × (ι → α)) : ι ⊕ (Σ _ : ι, Idx α) → Bool :=
    Sum.elim (fun i => decide (name p.1 = i)) fun k =>
      qubits (p.2 (if (name p.1, k.2) ∈ s then Equiv.swap i₀ (name p.1) k.1 else k.1)) k.2
  have all := Recodes.loop (c := 1) after fun s ⟨i, j⟩ hs => by
    rcases eq_or_ne i₀ i with rfl | hi
    · refine (Recodes.rename (.refl _) ?_).mono zero_le_one
      rintro p (k | ⟨k, l⟩)
      · rfl
      · by_cases e : name p.1 = i₀ <;> simp [after, e]
    · refine .gate (i := .inl i) (j := .inr ⟨i₀, j⟩) (k := .inr ⟨i, j⟩) (by simp) (by simp) (by simp [hi])
        (fun b => if b.1 then (b.1, b.2.2, b.2.1) else b) (Involutive.injective (by rintro ⟨_ | _, _⟩ <;> rfl))
        (fun p => by by_cases e : name p.1 = i <;> simp [after, e, hs]) ?_
      rintro p (k | ⟨k, l⟩) - h₀ h₁
      · rfl
      · by_cases e : name p.1 = i ∧ l = j
        · simp_all [after, Equiv.swap_apply_def]
        · simp [after, e]
  have inv : Involutive fun p : Hot ι × (ι → α) => (p.1, p.2 ∘ Equiv.swap i₀ (name p.1)) := fun p => by ext <;> simp
  have start : after ∅ = fun p => qubits p := by
    ext p (i | k)
    exacts [(hot p.1 i).symm, congrArg (fun i => qubits (p.2 i) k.2) (ite_eq_right (Finset.notMem_empty _))]
  have finish : after Finset.univ = fun p => qubits (inv.toPerm _ p) := by
    ext p (i | k)
    exacts [(hot p.1 i).symm, congrArg (fun i => qubits (p.2 i) k.2) (ite_eq_left (Finset.mem_univ _))]
  rw [start, finish] at all
  refine ((Recodes.runs (e := inv.toPerm _) all).mono (by simp [card_idx])).congr fun _ => ?_
  ext ⟨h, x⟩ ⟨h', x'⟩
  by_cases e : h = h' <;> simp [controlled_apply, basisMap_apply, Involutive.toPerm, e]
  rfl

end Shared.Quantum
