import PathHiding.Reductions.SmallRules

/-!
# Hybrid arguments with a polynomial loss

Suppose that the assumptions hold against circuits of size `S` with advantage `ε`, and let `C` be the `k`-th power of the
size of the construction. We write `μ ∼[A, k] ν` if circuits of size `S - C` tell `μ` from `ν` with advantage at most
`C ε`. The numbers `S` and `ε` and the size are kept in `A`.

So a reduction with a polynomial loss is a theorem of the form `∃ k, ∀ A, … ∼[A, k] …`. Its proof writes `_` for each
exponent, and Lean adds them up. A later proof uses the theorem through `choose_spec`.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- The size of a construction, and how secure its parts are assumed to be. -/
structure Budget where
  (size S : ℕ) (ε : ℝ) (nonneg : 0 ≤ ε)
  /-- Claims are made only for exponents up to this one. That lets a proof assume that a parameter is large enough. -/
  margin : ℕ

variable {X Y Z Ξ ι : Type} [Bits X] [Bits Y] [Bits Z]

/-- The laws are indistinguishable, with a loss of the `k`-th power of the size. -/
structure Alike (A : Budget) (k : ℕ) (μ ν : Law X) : Prop where
  indist : k ≤ A.margin → ∀ S, S + (A.size + 2) ^ k ≤ A.S → μ ≈[S, ((A.size + 2) ^ k : ℕ) * A.ε] ν

@[inherit_doc] scoped notation:50 μ:51 " ∼[" A ", " k "] " ν:51 => Alike A k μ ν

variable {A : Budget} {i j k m n t : ℕ} {μ ν π : Law X}

namespace Alike

/-- The meaning of the relation, for any bound `C` on the loss. -/
theorem indist_of_le (h : μ ∼[A, k] ν) {S C : ℕ} (margin : k ≤ A.margin) (loss : (A.size + 2) ^ k ≤ C)
    (size : S + C ≤ A.S) : μ ≈[S, C * A.ε] ν :=
  (h.indist margin S (by omega)).mono le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 loss) A.nonneg)

/-- It is enough to exhibit a small overhead `t` and a small factor `m`. -/
theorem intro (ht : AtMost A.size k t) (hm : AtMost A.size k m)
    (h : k ≤ A.margin → ∀ S, S + t ≤ A.S → μ ≈[S, m * A.ε] ν) : μ ∼[A, k] ν :=
  ⟨fun margin S size => (h margin S (by have := ht.le; omega)).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm.le) A.nonneg)⟩

theorem mono (h : μ ∼[A, j] ν) (le : j ≤ k) : μ ∼[A, k] ν :=
  intro (.mono ⟨le_rfl⟩ le) (.mono ⟨le_rfl⟩ le) fun margin => h.indist (le.trans margin)

/-- An assumption. -/
theorem of_indist (h : μ ≈[A.S, A.ε] ν) : μ ∼[A, 0] ν := ⟨fun _ _ size => h.mono (by omega) (by simp)⟩

theorem of_eq (h : μ = ν) : μ ∼[A, 0] ν := of_indist ((Indist.of_eq h).mono le_rfl A.nonneg)

theorem of_close {δ : ℝ} (h : Close δ μ ν) (le : δ ≤ A.ε) : μ ∼[A, 0] ν := of_indist (h.mono le).indist

theorem symm (h : μ ∼[A, k] ν) : ν ∼[A, k] μ := ⟨fun margin S size => (h.indist margin S size).symm⟩

theorem congr {μ' ν' : Law X} (h : μ ∼[A, k] ν) (left : μ' = μ) (right : ν' = ν) : μ' ∼[A, k] ν' := left ▸ right ▸ h

theorem trans (h : μ ∼[A, j] ν) (h' : ν ∼[A, k] π) : μ ∼[A, j + k + 1] π :=
  have sum : AtMost A.size (j + k + 1) ((A.size + 2) ^ j + (A.size + 2) ^ k) := .add ⟨le_rfl⟩ ⟨le_rfl⟩
  intro sum sum fun margin S size =>
    ((h.indist (by omega) S (by have := Nat.zero_le ((A.size + 2) ^ k); omega)).trans
      (h'.indist (by omega) S (by have := Nat.zero_le ((A.size + 2) ^ j); omega))).mono le_rfl
        (by rw [Nat.cast_add, add_mul])

instance : Trans (Alike (X := X) A j) (Alike A k) (Alike A (j + k + 1)) := ⟨trans⟩

theorem by_cases (p : Prop) (yes : p → μ ∼[A, j] ν) (no : ¬p → μ ∼[A, k] ν) : μ ∼[A, j + k] ν :=
  (Classical.em p).elim (fun h => (yes h).mono (j.le_add_right k)) fun h => (no h).mono (k.le_add_left j)

/-- A reduction that adds `t` gates and loses a factor `m`. -/
theorem reduce {μ' ν' : Law Y} (h : μ ∼[A, i] ν) (r : ∀ S ε, μ ≈[S + t, ε] ν → μ' ≈[S, m * ε] ν')
    (small : AtMost A.size j (t + m)) : μ' ∼[A, j + i + 1] ν' :=
  intro ((small.of_le (t.le_add_right m)).add ⟨le_rfl⟩)
    (((small.of_le (m.le_add_left t)).mul (k := i) ⟨le_rfl⟩).mono (Nat.le_succ _)) fun margin S size =>
      (r S _ (h.indist (by omega) _ (by omega))).mono le_rfl (by rw [Nat.cast_mul, mul_assoc])

/-- A small circuit computes the view from the string that is replaced. -/
theorem map (h : μ ∼[A, j] ν) (f : X → Y) (small : Small A.size k f) : μ.map f ∼[A, k + j + 1] ν.map f :=
  intro (.add ⟨le_rfl⟩ ⟨le_rfl⟩) (.mono (j := j) ⟨le_rfl⟩ (by omega)) fun margin S size =>
    (h.indist (by omega) (S + (A.size + 2) ^ k) (by omega)).map small.hasCirc le_rfl

/-- What both experiments draw first may be fixed. -/
theorem fix_support (ρ : Law Ξ) {f g : Ξ → Law X} (h : ∀ ξ ∈ ρ.support, f ξ ∼[A, k] g ξ) :
    ρ.bind f ∼[A, k] ρ.bind g :=
  ⟨fun margin S size D hD => (ρ.abs_ex_sub_le fun _ => le_rfl).trans
    (ρ.ex_le_const_support fun ξ hξ => (h ξ hξ).indist margin S size D hD)⟩

@[inherit_doc fix_support]
theorem fix {ρ : Law Ξ} {f g : Ξ → Law X} (h : ∀ ξ, f ξ ∼[A, k] g ξ) : ρ.bind f ∼[A, k] ρ.bind g :=
  fix_support ρ fun ξ _ => h ξ

/-- The same, outside a rare event. -/
theorem fix_unless {ρ : Law Ξ} {f g : Ξ → Law X} {bad : Ξ → Prop} (m : ℕ) (rare : ρ.pr bad ≤ m * A.ε)
    (h : ∀ ξ, ¬bad ξ → f ξ ∼[A, k] g ξ) : ρ.bind f ∼[A, k + m + 1] ρ.bind g :=
  intro (.mono (j := k) ⟨le_rfl⟩ (by omega)) (.add ⟨le_rfl⟩ (.const m)) fun margin S size =>
    (Indist.bind_bad ρ (mul_nonneg (Nat.cast_nonneg _) A.nonneg) fun ξ good => (h ξ good).indist (by omega) S size).mono
      le_rfl (by rw [Nat.cast_add, add_mul]; linarith)

/-- **The hybrid argument.** All steps have the same exponent, so a small number of them has a small loss. -/
theorem hybrid (H : ℕ → Law X) (few : AtMost A.size j n) (step : ∀ i < n, H i ∼[A, k] H (i + 1)) :
    H 0 ∼[A, j + k] H n :=
  intro (.mono ⟨le_rfl⟩ (k.le_add_left j)) (few.mul ⟨le_rfl⟩) fun margin S size =>
    (Indist.chain (H := H) fun i hi => (step i hi).indist (by omega) S size).mono le_rfl (by rw [Nat.cast_mul, mul_assoc])

theorem prod_right (μ : Law X) {μ' ν' : Law Y} (h : μ' ∼[A, k] ν') : μ.prod μ' ∼[A, k] μ.prod ν' :=
  ⟨fun margin S size => (h.indist margin S size).prod_right μ⟩

theorem prod_left (h : μ ∼[A, k] ν) (μ' : Law Y) : μ.prod μ' ∼[A, k] ν.prod μ' :=
  ⟨fun margin S size => ((h.indist margin S size).prod (.refl μ')).mono le_rfl (add_zero _).le⟩

theorem prod {μ' ν' : Law Y} (h : μ ∼[A, j] ν) (h' : μ' ∼[A, k] ν') : μ.prod μ' ∼[A, j + k + 1] ν.prod ν' :=
  (h.prod_left μ').trans (h'.prod_right ν)

theorem pi [Finite ι] {Y : ι → Type} [∀ i, Bits (Y i)] {μ ν : ∀ i, Law (Y i)} (few : AtMost A.size j (Nat.card ι))
    (h : ∀ i, μ i ∼[A, k] ν i) : Law.pi μ ∼[A, j + k] Law.pi ν :=
  have := Fintype.ofFinite ι
  intro (.mono ⟨le_rfl⟩ (k.le_add_left j)) (few.mul ⟨le_rfl⟩) fun margin S size =>
    (Indist.pi fun i => (h i).indist (by omega) S size).mono le_rfl (by simp [mul_assoc])

end Alike

/-! ## Randomized reductions -/

/-- A reduction can run `f`: its output looks like that of a randomly chosen small circuit. -/
structure Feasible (A : Budget) (k : ℕ) (f : X → Law Y) : Prop where
  exists_circuit : ∃ C : Law (X → Y), (∀ c ∈ C.support, Small A.size k c) ∧ ∀ x, f x ∼[A, k] C.map (· x)

theorem Alike.bind (h : μ ∼[A, j] ν) {f : X → Law Y} (hf : Feasible A k f) :
    μ.bind f ∼[A, k + (k + j + 1) + 1 + k + 1] ν.bind f :=
  let ⟨C, small, same⟩ := hf.exists_circuit
  ((Alike.fix same).trans ((Alike.fix_support C fun c hc => h.map c (small c hc)).congr (μ.bind_comm C _)
    (ν.bind_comm C _))).trans (Alike.fix same).symm

namespace Feasible
variable {f g : X → Law Y}

theorem mono (h : Feasible A j f) (le : j ≤ k) : Feasible A k f :=
  let ⟨C, small, same⟩ := h.exists_circuit
  ⟨C, fun c hc => (small c hc).mono le, fun x => (same x).mono le⟩

/-- A small circuit with random constants. -/
theorem of_small (ρ : Law Ξ) {F : X → Ξ → Y} (small : ∀ ξ, Small A.size k (F · ξ)) :
    Feasible A k fun x => ρ.map (F x) :=
  ⟨ρ.map fun ξ x => F x ξ, fun _ hc => let ⟨ξ, _, eq⟩ := Law.mem_support_map.1 hc; eq ▸ small ξ,
    fun _ => (Alike.of_eq rfl).mono k.zero_le⟩

theorem pure {F : X → Y} (small : Small A.size k F) : Feasible A k fun x => Law.pure (F x) :=
  of_small (Law.pure ()) (F := fun x _ => F x) fun _ => small

theorem of_alike (h : Feasible A k g) (alike : ∀ x, f x ∼[A, j] g x) : Feasible A (j + k + 1) f :=
  let ⟨C, small, same⟩ := h.exists_circuit
  ⟨C, fun c hc => (small c hc).mono (by omega), fun x => (alike x).trans (same x)⟩

theorem comp (h : Feasible A j f) (F : Z → X) (small : Small A.size k F) : Feasible A (j + k + 1) fun z => f (F z) := by
  obtain ⟨C, circuits, same⟩ := h.exists_circuit
  refine ⟨C.map fun c z => c (F z), fun _ mem => ?_, fun z => (same (F z)).mono (by omega)⟩
  obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 mem
  exact .comp (circuits c hc).hasCirc F ⟨le_rfl⟩ small

/-- Coins that do not depend on the input may be fixed. -/
theorem fix {ρ : Law Ξ} {F : X → Ξ → Law Y} (h : ∀ ξ, Feasible A k (F · ξ)) : Feasible A k fun x => ρ.bind (F x) := by
  choose C small same using fun ξ => (h ξ).exists_circuit
  refine ⟨ρ.bind C, fun c hc => ?_, fun x => Alike.fix (g := fun ξ => (C ξ).map (· x)) fun ξ => same ξ x⟩
  obtain ⟨ξ, -, hc⟩ := Law.mem_support_bind.1 hc
  exact small ξ c hc

theorem bind {F : X → Y → Law Z} (hf : Feasible A j f) (hF : Feasible A k fun p : X × Y => F p.1 p.2) :
    Feasible A (j + 4 * k + 16) fun x => (f x).bind (F x) := by
  obtain ⟨C, small, same⟩ := hf.exists_circuit
  obtain ⟨D, small', same'⟩ := hF.exists_circuit
  refine ⟨(C.prod D).map fun c x => c.2 (x, c.1 x), fun _ mem => ?_, fun x => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 mem
    obtain ⟨hc, hd⟩ := Law.mem_support_prod.1 hc
    exact (Small.comp (small' _ hd).hasCirc _ ⟨le_rfl⟩ (Small.id.pair (small _ hc))).mono (by omega)
  · exact (((same x).bind (hF.comp (fun y => (x, y)) (Small.const.pair .id))).trans
      (Alike.fix (ρ := C) fun c => same' (x, c x))).mono (by omega)

end Feasible

/-- Applies the randomized maps `f (n - 1)`, …, `f 0` in this order. -/
def countdown {X : Type} (f : ℕ → X → Law X) : ℕ → X → Law X
  | 0, x => Law.pure x
  | n + 1, x => (f n x).bind (countdown f n)

/-- Two sequences of maps have alike compositions if each map of the first can be exchanged for its counterpart, given
that the maps applied after it have been exchanged already. -/
theorem Alike.countdown {X : Type} {f g : ℕ → X → Law X} {out : X → Y} (few : AtMost A.size j n)
    (step : ∀ i < n, ∀ x,
      ((f i x).bind (countdown g i)).map out ∼[A, k] ((g i x).bind (countdown g i)).map out) (x : X) :
    (countdown f n x).map out ∼[A, j + k] (countdown g n x).map out := by
  refine .intro (.mono ⟨le_rfl⟩ (k.le_add_left j)) (few.mul ⟨le_rfl⟩) fun margin S size => ?_
  clear few
  induction n generalizing x with
  | zero => exact (Indist.refl _).mono le_rfl (by simp)
  | succ n ih =>
    refine ((Indist.bind (f n x) (ih fun i hi => step i (by omega))).trans
      ((step n n.lt_succ_self x).indist (by omega) S size)).mono le_rfl (le_of_eq ?_)
    rw [Nat.succ_mul, Nat.cast_add, add_mul]

/-- A reduction can run a small number of feasible maps one after another. -/
theorem Feasible.countdown {f : ℕ → X → Law X} (few : AtMost A.size j n) (h : ∀ i, Feasible A k (f i)) :
    Feasible A (j + (j + k + k + 1)) (PathHiding.countdown f n) := by
  choose C small same using fun i => (h i).exists_circuit
  have circuits (m : ℕ) : ∃ D : Law (X → X), (∀ c ∈ D.support, HasCirc c (m * (A.size + 2) ^ k)) ∧
      ∀ x, PathHiding.countdown (fun i x => (C i).map (· x)) m x = D.map (· x) := by
    induction m with
    | zero => exact ⟨.pure fun x => x, fun c hc => by obtain rfl : c = _ := (by simpa using hc); exact IsProj.id.hasCirc,
        fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨D, size, run⟩ := ih
      refine ⟨((C m).prod D).map fun c x => c.2 (c.1 x), fun _ mem => ?_,
        fun x => congrArg ((C m).map (· x)).bind (funext run)⟩
      obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 mem
      obtain ⟨hc, hd⟩ := Law.mem_support_prod.1 hc
      exact ((size _ hd).comp (small m _ hc).hasCirc).mono (Nat.succ_mul ..).ge
  choose D size run using circuits
  have sized {m : ℕ} (le : m ≤ n) (c) (hc : c ∈ (D m).support) : Small A.size (j + k) c :=
    .of_hasCirc (size m c hc) ((few.of_le le).mul ⟨le_rfl⟩)
  refine ⟨D n, fun c hc => (sized le_rfl c hc).mono (by omega), fun x => ?_⟩
  rw [← run]
  refine Alike.countdown (out := fun x => x) few (fun i hi x => ?_) x
  rw [funext (run i)]
  exact (Alike.fix_support (D i) fun c hc => (same i x).map c (sized hi.le c hc)).congr ((f i x).bind_comm (D i) _)
    (((C i).map (· x)).bind_comm (D i) _)

end PathHiding
