import KRW.Formulas.Cost
import Shared.Complexity.Bits.Projection

/-!
# Formulas on structured inputs

The inputs in this proof are matrices, puzzles and tuples of them, that is, elements of a type that is made of bits. The
relations `M.Decides d p` and `M.Computes d φ` say that formulas of cost at most `d` in those bits decide the predicate `p`, or
give every bit of `φ`. Not every string need stand for an element of the type, so a subtype is a promise.
-/

noncomputable section

namespace KRW

open Complexity Finset

variable {α β γ ι : Type} [Bits α] [Bits β] [Bits γ] {M : Measure} {d d' b : ℝ} {p q : α → Prop}

/-- The string that a formula sees. -/
def input (x : α) : Idx α → Bool := fun i => bit i x = 1

/-- An input with a promise has the same bits as one without. -/
scoped instance bitsSubtype {P : α → Prop} : Bits (Subtype P) := .comap Subtype.val

@[fun_prop] theorem isProj_val {P : β → Prop} {φ : α → Subtype P} (h : IsProj φ) : IsProj fun x => (φ x).val := h

@[fun_prop] theorem isProj_subtypeMk {P : β → Prop} {φ : α → β} (h : IsProj φ) (hP : ∀ x, P (φ x)) :
    IsProj fun x => (⟨φ x, hP x⟩ : Subtype P) := h

theorem isProj_entry {m n : Type} [Finite m] [Finite n] {A : α → Matrix m n β} (h : IsProj A) (i : m) (j : n) :
    IsProj fun x => A x i j := fun k => h ⟨i, j, k⟩

theorem isProj_matrix {m n : Type} [Finite m] [Finite n] {A : α → Matrix m n β} (h : ∀ i j, IsProj fun x => A x i j) :
    IsProj A := fun k => h k.1 k.2.1 k.2.2

namespace Measure

/-- A formula of cost at most `d` decides `p`. -/
def Decides (M : Measure) (d : ℝ) (p : α → Prop) : Prop :=
  ∃ F : DeMorganFormula (Idx α), M.cost F ≤ d ∧ ∀ x, F.eval (input x) = true ↔ p x

/-- Every bit of `φ` has a formula of cost at most `d`. -/
structure Computes (M : Measure) (d : ℝ) (φ : α → β) : Prop where
  nonneg : 0 ≤ d
  bit : ∀ j, M.Decides d fun x => bit j (φ x) = 1

namespace Decides

theorem nonneg (h : M.Decides d p) : 0 ≤ d := h.elim fun F hF => (cost_nonneg F).trans hF.1

theorem mono (h : M.Decides d p) (le : d ≤ d') : M.Decides d' p := Exists.imp (fun _ hF => ⟨hF.1.trans le, hF.2⟩) h

theorem congr (h : M.Decides d p) (e : ∀ x, p x ↔ q x) : M.Decides d q :=
  Exists.imp (fun _ hF => ⟨hF.1, fun x => (hF.2 x).trans (e x)⟩) h

/-- A bound on depth is a bound on either measure. -/
theorem of_depth (h : depth.Decides d p) : M.Decides d p := Exists.imp (fun F hF => ⟨(cost_le_depth F).trans hF.1, hF.2⟩) h

theorem to_logSize (h : M.Decides d p) : logSize.Decides d p :=
  Exists.imp (fun F hF => ⟨(lg_size_le_cost F).trans hF.1, hF.2⟩) h

theorem const (hd : 0 ≤ d) (P : Prop) : M.Decides d fun _ : α => P := by
  classical
  exact ⟨.const P, by simpa, by simp [DeMorganFormula.eval]⟩

theorem bit (i : Idx α) : M.Decides 0 fun x : α => bit i x = 1 :=
  ⟨.lit i true, by simp, by simp [DeMorganFormula.eval, input]⟩

theorem not (h : M.Decides d p) : M.Decides d fun x => ¬ p x := by
  obtain ⟨F, cost, hF⟩ := h
  exact ⟨F.negation, by simpa, by simp [← hF]⟩

theorem and (hp : M.Decides d p) (hq : M.Decides d q) : M.Decides (d + 1) fun x => p x ∧ q x := by
  obtain ⟨F, cF, hF⟩ := hp
  obtain ⟨G, cG, hG⟩ := hq
  exact ⟨F.and G, cost_and cF cG, by simp [DeMorganFormula.eval, hF, hG]⟩

theorem or (hp : M.Decides d p) (hq : M.Decides d q) : M.Decides (d + 1) fun x => p x ∨ q x :=
  (hp.not.and hq.not).not.congr fun _ => by tauto

theorem iff (hp : M.Decides d p) (hq : M.Decides d q) : M.Decides (d + 2) fun x => p x ↔ q x :=
  (((hp.and hq).or (hp.not.and hq.not)).mono (by linarith)).congr fun _ => by tauto

/-- An AND of `2ᵏ` conditions adds `k`. -/
theorem forall_mem_of_card_le {p : ι → α → Prop} {s : Finset ι} {k : ℕ} (hd : 0 ≤ d) (hs : #s ≤ 2 ^ k)
    (h : ∀ i ∈ s, M.Decides d (p i)) : M.Decides (d + k) fun x => ∀ i ∈ s, p i x := by
  classical
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact (const (by simpa) True).congr (by simp)
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hs ne.card_pos)
      simpa using h
  | succ k ih =>
    obtain ⟨t, sub, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    have left := ih (s := t) (by omega) fun i hi => h i (sub hi)
    have right := ih (s := s \ t) (by have := card_sdiff_add_card_eq_card sub; omega) fun i hi => h i (mem_sdiff.1 hi).1
    exact ((left.and right).mono (by push_cast; linarith)).congr fun x => by rw [← forall_mem_union, union_sdiff_of_subset sub]

theorem forall_mem {p : ι → α → Prop} {s : Finset ι} (hd : 0 ≤ d) (hs : lg #s ≤ b) (h : ∀ i ∈ s, M.Decides d (p i)) :
    M.Decides (d + b + 1) fun x => ∀ i ∈ s, p i x :=
  (forall_mem_of_card_le hd (le_two_pow_ceil hs) h).mono (by linarith [Nat.ceil_lt_add_one ((lg_nonneg _).trans hs)])

theorem exists_mem {p : ι → α → Prop} {s : Finset ι} (hd : 0 ≤ d) (hs : lg #s ≤ b) (h : ∀ i ∈ s, M.Decides d (p i)) :
    M.Decides (d + b + 1) fun x => ∃ i ∈ s, p i x :=
  (forall_mem hd hs fun i hi => (h i hi).not).not.congr (by simp)

theorem all [Fintype ι] {p : ι → α → Prop} (hd : 0 ≤ d) (hι : lg (Fintype.card ι) ≤ b) (h : ∀ i, M.Decides d (p i)) :
    M.Decides (d + b + 1) fun x => ∀ i, p i x := (forall_mem (s := univ) hd hι fun i _ => h i).congr (by simp)

theorem any [Fintype ι] {p : ι → α → Prop} (hd : 0 ≤ d) (hι : lg (Fintype.card ι) ≤ b) (h : ∀ i, M.Decides d (p i)) :
    M.Decides (d + b + 1) fun x => ∃ i, p i x := (exists_mem (s := univ) hd hι fun i _ => h i).congr (by simp)

/-- A formula applied to bits that have been computed already. -/
theorem formula (F : DeMorganFormula ι) {v : α → ι → Bool} (hd : 0 ≤ d) (h : ∀ i, M.Decides d fun x => v x i = true) :
    M.Decides (M.cost F + d) fun x => F.eval (v x) = true := by
  choose σ cost hσ using h
  refine ⟨F.subst σ, cost_subst hd cost F, fun x => ?_⟩
  rw [F.eval_subst, funext fun i => Bool.eq_iff_iff.2 (hσ i x)]

theorem comp {p : β → Prop} {φ : α → β} (hp : M.Decides d p) (hφ : M.Computes d' φ) :
    M.Decides (d + d') fun x => p (φ x) := by
  obtain ⟨F, cost, hF⟩ := hp
  exact ((formula F (v := fun x => input (φ x)) hφ.nonneg fun j => (hφ.bit j).congr (by simp [input])).mono
    (by linarith)).congr fun x => hF _

end Decides

namespace Computes

variable {φ ψ : α → β}

theorem mono (h : M.Computes d φ) (le : d ≤ d') : M.Computes d' φ := ⟨h.nonneg.trans le, fun j => (h.bit j).mono le⟩

theorem congr (h : M.Computes d φ) (e : ∀ x, φ x = ψ x) : M.Computes d ψ := funext e ▸ h

theorem of_depth (h : depth.Computes d φ) : M.Computes d φ := ⟨h.nonneg, fun j => (h.bit j).of_depth⟩

theorem const (hd : 0 ≤ d) (c : β) : M.Computes d fun _ : α => c := ⟨hd, fun _ => .const hd _⟩

/-- Moving bits around is free. -/
theorem proj (h : IsProj φ := by fun_prop) : M.Computes 0 φ := by
  refine ⟨le_rfl, fun j => ?_⟩
  rcases h j with ⟨i, e⟩ | ⟨c, e⟩
  · exact (Decides.bit i).congr fun x => by rw [e]
  · exact (Decides.const le_rfl (c = 1)).congr fun x => by rw [← congrFun e x]

theorem comp {χ : β → γ} (hχ : M.Computes d χ) (hφ : M.Computes d' φ) : M.Computes (d + d') fun x => χ (φ x) :=
  ⟨add_nonneg hχ.nonneg hφ.nonneg, fun j => (hχ.bit j).comp hφ⟩

theorem comp_proj {χ : β → γ} (hχ : M.Computes d χ) (φ : α → β) (h : IsProj φ := by fun_prop) :
    M.Computes d fun x => χ (φ x) := by simpa using hχ.comp (proj h)

theorem proj_comp (hφ : M.Computes d φ) (χ : β → γ) (h : IsProj χ := by fun_prop) : M.Computes d fun x => χ (φ x) := by
  simpa using (proj h).comp hφ

theorem prod {χ : α → γ} (hφ : M.Computes d φ) (hχ : M.Computes d χ) : M.Computes d fun x => (φ x, χ x) :=
  ⟨hφ.nonneg, by rintro (j | j); exacts [hφ.bit j, hχ.bit j]⟩

theorem pi [Finite ι] {φ : α → ι → β} (hd : 0 ≤ d) (h : ∀ i, M.Computes d fun x => φ x i) : M.Computes d φ :=
  ⟨hd, fun j => (h j.1).bit j.2⟩

theorem apply [Finite ι] {φ : α → ι → β} (h : M.Computes d φ) (i : ι) : M.Computes d fun x => φ x i :=
  ⟨h.nonneg, fun j => h.bit ⟨i, j⟩⟩

theorem matrix {m n : Type} [Finite m] [Finite n] {A : α → Matrix m n β} (hd : 0 ≤ d)
    (h : ∀ i j, M.Computes d fun x => A x i j) : M.Computes d A := ⟨hd, fun k => (h k.1 k.2.1).bit k.2.2⟩

theorem entry {m n : Type} [Finite m] [Finite n] {A : α → Matrix m n β} (h : M.Computes d A) (i : m) (j : n) :
    M.Computes d fun x => A x i j := ⟨h.nonneg, fun k => h.bit ⟨i, j, k⟩⟩

theorem ite [DecidablePred p] (hp : M.Decides d p) (hφ : M.Computes d φ) (hψ : M.Computes d ψ) :
    M.Computes (d + 2) fun x => if p x then φ x else ψ x :=
  ⟨by linarith [hp.nonneg], fun j => (((hp.and (hφ.bit j)).or (hp.not.and (hψ.bit j))).mono (by linarith)).congr
    fun x => by by_cases h : p x <;> simp [h]⟩

theorem eq_one {f : α → F2} (h : M.Computes d f) : M.Decides d fun x => f x = 1 := h.bit ()

theorem eq_true {f : α → Bool} (h : M.Computes d f) : M.Decides d fun x => f x = true :=
  (h.bit ()).congr fun x => by cases f x <;> decide

end Computes

theorem Decides.comp_proj {p : β → Prop} (hp : M.Decides d p) (φ : α → β) (h : IsProj φ := by fun_prop) :
    M.Decides d fun x => p (φ x) := by simpa using hp.comp (.proj h)

theorem Decides.computes {f : α → F2} (h : M.Decides d fun x => f x = 1) : M.Computes d f := ⟨h.nonneg, fun _ => h⟩

theorem Decides.computes_bool {f : α → Bool} (h : M.Decides d fun x => f x = true) : M.Computes d f :=
  ⟨h.nonneg, fun _ => h.congr fun x => by cases f x <;> simp⟩

end Measure

end KRW
