import EKEX.Cost.Circuits

/-! # Circuits for sets, permutations and small numbers -/

noncomputable section
namespace EKEX
open Complexity
open Fintype (card)

/-- The number `f x` is at most `b`, and a circuit of `s` gates writes it in binary. -/
def Counts {α : Type} [Bits α] (f : α → ℕ) (b s : ℕ) : Prop := ∃ g : α → Fin (b + 1), HasCirc g s ∧ ∀ x, f x = g x

variable {α : Type} [Bits α]

theorem Counts.mono {f : α → ℕ} {b s t : ℕ} : Counts f b s → s ≤ t → Counts f b t | ⟨g, h, e⟩, le => ⟨g, h.mono le, e⟩
theorem Counts.congr {f : α → ℕ} {b s : ℕ} {g : α → ℕ} (h : Counts f b s) (e : ∀ x, g x = f x) : Counts g b s := funext e ▸ h

variable {β ι κ ν : Type} [Bits β] [Bits ν] {b c k l m n s t u : ℕ}

namespace Circuit

/-! ## Sets -/

@[circuit] theorem mem [Finite ι] {i : ι} : HasCirc (fun A : Finset ι => i ∈ A) 0 := recode input fun j => ⟨⟨i, j⟩, fun _ => rfl⟩

attribute [circuit] Finset.mem_filter Finset.mem_union Finset.mem_inter Finset.mem_sdiff Finset.mem_compl Finset.mem_insert
  Finset.mem_erase Finset.mem_image Finset.mem_singleton Finset.subset_iff Set.mem_ofPred_eq

theorem finset [Finite ι] {A : α → Finset ι} (h : HasCirc (fun x i => i ∈ A x) s) : HasCirc A s := h

@[circuit] theorem filter [Finite ι] {A : α → Finset ι} {P : α → ι → Prop} {_ : ∀ x, DecidablePred (P x)}
    (h : HasCirc (fun x i => i ∈ A x ∧ P x i) s) : HasCirc (fun x => (A x).filter (P x)) s := finset (by simpa using h)

@[circuit] theorem image [Finite ι] [DecidableEq ι] {A : α → Finset κ} {f : α → κ → ι}
    (h : HasCirc (fun x i => ∃ k ∈ A x, f x k = i) s) : HasCirc (fun x => (A x).image (f x)) s := finset (by simpa using h)

section
variable [Fintype ι] [DecidableEq ι] (A B : Finset ι)
@[circuit] theorem union_eq : A ∪ B = Finset.univ.filter fun i => i ∈ A ∨ i ∈ B := by ext; simp
@[circuit] theorem inter_eq : A ∩ B = A.filter (· ∈ B) := by ext; simp
@[circuit] theorem sdiff_eq : A \ B = A.filter (· ∉ B) := by ext; simp
@[circuit] theorem compl_eq : Aᶜ = Finset.univ.filter (· ∉ A) := by ext; simp
@[circuit] theorem insert_eq (a : ι) : insert a A = Finset.univ.filter fun i => i = a ∨ i ∈ A := by ext; simp
end

/-! ## Permutations -/

@[circuit] theorem coe [Finite ι] : HasCirc (fun π : ι ≃ β => ⇑π) 0 := recode input fun j => ⟨j, fun _ => rfl⟩
@[circuit] theorem val {P : β → Prop} : HasCirc (fun x : Subtype P => x.1) 0 := recode input fun j => ⟨j, fun _ => rfl⟩

theorem equiv [Finite ι] {π : α → ι ≃ β} (h : HasCirc (fun x i => π x i) s) : HasCirc π s := h

@[circuit] theorem mul_perm [Finite ν] (h : HasCirc (fun (x : Equiv.Perm ν × Equiv.Perm ν) i => x.1 (x.2 i)) u)
    {π σ : α → Equiv.Perm ν} (hπ : HasCirc π s) (hσ : HasCirc σ t) : HasCirc (fun x => π x * σ x) (s + t + u) :=
  HasCirc.comp₂ (φ := fun a b : Equiv.Perm ν => a * b) (equiv h) hπ hσ

@[circuit] theorem inv_perm [Fintype ν] [Faithful ν] (size : card ν ≤ n) (length : len ν ≤ l) :
    HasCirc (fun π : Equiv.Perm ν => π⁻¹) (n * (l * (n * (2 * l + 3) + 1))) :=
  equiv <| table _ size fun i => of_graph size length fun v =>
    (((eq length).comp₂ (entry coe v) (const i)).mono (by omega)).congr fun π =>
      propext ((Equiv.symm_apply_eq π).trans eq_comm)

@[circuit] theorem swap [Finite ν] [DecidableEq ν]
    (h : HasCirc (fun (x : ν × ν) i => if i = x.1 then x.2 else if i = x.2 then x.1 else i) u) {f g : α → ν} (hf : HasCirc f s)
    (hg : HasCirc g t) : HasCirc (fun x => Equiv.swap (f x) (g x)) (s + t + u) :=
  HasCirc.comp₂ (φ := fun a b : ν => Equiv.swap a b) (equiv (h.congr fun _ => funext fun _ => Equiv.swap_apply_def _ _ _)) hf hg

@[circuit] theorem symm_eq (π : Equiv.Perm ι) : π.symm = π⁻¹ := rfl
@[circuit] theorem trans_eq (π σ : Equiv.Perm ι) : π.trans σ = σ * π := rfl

end Circuit

/-! ## Numbers

Arithmetic is by tables, which is good enough for numbers up to a few million. -/

namespace Counts

theorem const (c : ℕ) (h : c ≤ b) : Counts (fun _ : α => c) b 0 := ⟨_, Circuit.const ⟨c, by omega⟩, fun _ => rfl⟩

theorem after {g : β → ℕ} : Counts g b s → ∀ f : α → β, HasCirc f t → Counts (fun x => g (f x)) b (s + t)
  | ⟨_, h, e⟩, _, hf => ⟨_, h.comp hf, fun _ => e _⟩

theorem share (f : α → β) (g : α × β → ℕ) (hf : HasCirc f s) : Counts g b t → Counts (fun x => g (x, f x)) b (s + t)
  | ⟨_, h, e⟩ => ⟨_, hf.share h, fun _ => e _⟩

@[circuit] theorem cases [Fintype ν] [Faithful ν] {a : α → ν} {f : α → ν → ℕ} (ha : HasCirc a t) (size : card ν ≤ n)
    (h : ∀ v, Counts (fun x => f x v) b s) (sizes : len ν + 2 * len (Fin (b + 1)) ≤ l) :
    Counts (fun x => caseOn (a x) (f x)) b (t + n * (s + l)) := by
  choose g hg e using h
  exact ⟨_, Circuit.cases (f := fun x v => g v x) ha size sizes hg, fun x => e _ x⟩

@[circuit] theorem sum {T : Finset ι} {f : α → ι → ℕ} (size : T.card ≤ n) (h : ∀ i, Counts (fun x => f x i) b s)
    (step : card (Fin (b + 1) × Fin (n * b + 1)) * (len (Fin (b + 1) × Fin (n * b + 1)) + 2 * len (Fin (n * b + 1))) ≤ l) :
    Counts (fun x => T.sum (f x)) (n * b) (n * (s + l)) := by
  classical
  choose g hg e using h
  refine mono ?_ (Nat.mul_le_mul_right _ size)
  induction T using Finset.induction_on with
  | empty => simpa using const (α := α) 0 (Nat.zero_le (n * b))
  | insert a T new ih =>
    obtain ⟨total, ht, et⟩ := ih ((Finset.card_le_card (Finset.subset_insert _ _)).trans size)
    have add := (HasCirc.table fun y : Fin (b + 1) × Fin (n * b + 1) =>
      (⟨min (y.1 + y.2) (n * b), by omega⟩ : Fin (n * b + 1))).mono step
    refine ⟨_, (add.comp ((hg a).prodMk ht)).mono (by rw [Finset.card_insert_of_notMem new]; linarith), fun x => ?_⟩
    have : (insert a T).sum (f x) ≤ n * b :=
      (Finset.sum_le_sum fun i _ => (e i x).trans_le (Fin.is_le _)).trans (by simpa using Nat.mul_le_mul_right b size)
    simp only [Finset.sum_insert new, ← e, ← et] at this ⊢
    exact (min_eq_left this).symm

@[circuit] theorem ite {P : α → Prop} {_ : ∀ x, Decidable (P x)} {f g : α → ℕ} (hP : HasCirc P u) (hf : Counts f b s)
    (hg : Counts g c t)
    (step : card (Bool × Fin (b + 1) × Fin (c + 1)) * (len (Bool × Fin (b + 1) × Fin (c + 1)) + 2 * len (Fin (b + c + 1))) ≤ l) :
    Counts (fun x => if P x then f x else g x) (b + c) (l + (u + (s + t))) := by
  obtain ⟨⟨f', hf, ef⟩, ⟨g', hg, eg⟩⟩ := And.intro hf hg
  have choose := (HasCirc.table fun y : Bool × Fin (b + 1) × Fin (c + 1) =>
    (⟨if y.1 then y.2.1 else y.2.2, by split <;> omega⟩ : Fin (b + c + 1))).mono step
  exact ⟨_, choose.comp ((Circuit.decide hP : HasCirc (fun x => decide (P x)) u).prodMk (hf.prodMk hg)), fun x => by simp [ef, eg]⟩

@[circuit] theorem card_set [Fintype ι] {A : α → Finset ι}
    (h : Counts (fun x => ∑ i, @_root_.ite ℕ (i ∈ A x) (Classical.propDecidable _) 1 0) b s) : Counts (fun x => (A x).card) b s :=
  h.congr fun x => Eq.trans (congrArg Finset.card (by ext; simp)) (@Finset.card_filter _ (· ∈ A x) (fun _ => Classical.propDecidable _) .univ)

@[circuit] theorem card_filter {T : Finset ι} {P : α → ι → Prop} {_ : ∀ x, DecidablePred (P x)}
    (h : Counts (fun x => ∑ i ∈ T, if P x i then 1 else 0) b s) : Counts (fun x => (T.filter (P x)).card) b s :=
  h.congr fun _ => Finset.card_filter _ _

@[circuit] theorem weight [Fintype ι] [Zero κ] [DecidableEq κ] {v : α → ι → κ}
    (h : Counts (fun x => (Finset.univ.filter fun i => v x i ≠ 0).card) b s) : Counts (fun x => hammingNorm (v x)) b s := h

@[circuit] theorem distance [Fintype ι] [DecidableEq κ] {v w : α → ι → κ}
    (h : Counts (fun x => (Finset.univ.filter fun i => v x i ≠ w x i).card) b s) : Counts (fun x => hammingDist (v x) (w x)) b s := h

end Counts

/-- Anything that depends on a small number. -/
@[circuit] theorem Circuit.number {a : α → ℕ} {f : α → ℕ → β} (ha : Counts a b t) (sizes : len (Fin (b + 1)) + 2 * len β ≤ l)
    (h : ∀ v ≤ b, HasCirc (fun x => f x v) s) : HasCirc (fun x => caseOn (a x) (f x)) (t + (b + 1) * (s + l)) := by
  obtain ⟨g, hg, e⟩ := ha
  exact (Circuit.cases (f := fun x v => f x v.val) hg (by simp) sizes fun v => h v v.is_le).congr fun x => congrArg (f x) (e x)

end EKEX
