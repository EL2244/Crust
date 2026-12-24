import Shared.Complexity.Circuit.Gates

/-! Circuits on truth values, and circuits between tuples of bits as lists of gates. -/

noncomputable section

namespace Complexity

/-- The bit of a truth value. -/
def F2.ofBool (b : Bool) : F2 := if b then 1 else 0
/-- The truth value of a bit. -/
def F2.toBool (c : F2) : Bool := decide (c = 1)

@[simp] theorem F2.toBool_ofBool (b : Bool) : F2.toBool (F2.ofBool b) = b := by decide +revert
@[simp] theorem F2.ofBool_toBool (c : F2) : F2.ofBool (F2.toBool c) = c := by decide +revert
@[simp] theorem F2.ofBool_eq_one {b : Bool} : F2.ofBool b = 1 ↔ b = true := by decide +revert
@[simp] theorem F2.toBool_eq_true {c : F2} : F2.toBool c = true ↔ c = 1 := decide_eq_true_iff

variable {α β ι κ : Type} [Bits α] [Bits β] {s t : ℕ}

@[fun_prop] theorem IsProj.ofBool {f : α → Bool} (h : IsProj f) : IsProj fun x => F2.ofBool (f x) := h

@[fun_prop] theorem IsProj.toBool {f : α → F2} (h : IsProj f) : IsProj fun x => F2.toBool (f x) := by
  have : IsProj fun x => F2.ofBool (F2.toBool (f x)) := by simpa only [F2.ofBool_toBool] using h
  exact this

theorem HasCirc.ofBool {f : α → Bool} (h : HasCirc f s) : HasCirc (fun x => F2.ofBool (f x)) s := h

theorem HasCirc.toBool {f : α → F2} (h : HasCirc f s) : HasCirc (fun x => F2.toBool (f x)) s :=
  IsProj.id.toBool.comp_circ h

/-- A test may give its result as a truth value or as a bit. -/
theorem hasCirc_decide {p : α → Prop} [DecidablePred p] :
    HasCirc (fun x => decide (p x)) s ↔ HasCirc (fun x => if p x then (1 : F2) else 0) s :=
  ⟨fun h => h.ofBool.congr fun x => by simp [F2.ofBool],
    fun h => h.toBool.congr fun x => by by_cases hx : p x <;> simp [hx, F2.toBool]⟩

theorem HasCirc.boolOp (op : Bool → Bool → Bool) {f g : α → Bool} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => op (f x) (g x)) (s + t + 1) :=
  (hf.ofBool.op (fun a b => F2.ofBool (op (F2.toBool a) (F2.toBool b))) hg.ofBool).toBool.congr fun x => by simp

theorem HasCirc.not {f : α → Bool} (hf : HasCirc f s) : HasCirc (fun x => !f x) (s + 1) :=
  hf.boolOp (fun a _ => !a) ((IsProj.const false).hasCirc (s := 0))

/-- Choosing between two values according to a test. -/
theorem HasCirc.ifThenElse {p : α → Prop} [DecidablePred p] {f g : α → β} {u : ℕ} (hp : HasCirc (fun x => decide (p x)) u)
    (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun x => if p x then f x else g x) (u + s + t + 3 * len β) :=
  (hp.ofBool.ite hf hg).congr fun x => by simp

theorem HasCirc.decideEq [Faithful β] [DecidableEq β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => decide (f x = g x)) (s + t + 2 * len β) := hasCirc_decide.2 (hf.eqTest hg)

theorem HasCirc.all (l : List ι) {f : ι → α → Bool} (h : ∀ i ∈ l, HasCirc (f i) s) :
    HasCirc (fun x => l.all (f · x)) (l.length * (s + 1)) := by
  induction l with
  | nil => exact (IsProj.const true).hasCirc
  | cons i l ih =>
    exact ((h i (by simp)).boolOp and (ih fun j hj => h j (by simp [hj]))).mono (by simp [Nat.succ_mul]; omega)

theorem HasCirc.any (l : List ι) {f : ι → α → Bool} (h : ∀ i ∈ l, HasCirc (f i) s) :
    HasCirc (fun x => l.any (f · x)) (l.length * (s + 1)) := by
  induction l with
  | nil => exact (IsProj.const false).hasCirc
  | cons i l ih =>
    exact ((h i (by simp)).boolOp or (ih fun j hj => h j (by simp [hj]))).mono (by simp [Nat.succ_mul]; omega)

theorem HasCirc.decideForall [Fintype ι] {f : ι → α → Bool} [∀ x, Decidable (∀ i, f i x = true)] (h : ∀ i, HasCirc (f i) s) :
    HasCirc (fun x => decide (∀ i, f i x = true)) (Fintype.card ι * (s + 1)) :=
  ((HasCirc.all Finset.univ.toList fun i _ => h i).congr fun x => by rw [Bool.eq_iff_iff]; simp).mono (by simp)

theorem HasCirc.decideExists [Fintype ι] {f : ι → α → Bool} [∀ x, Decidable (∃ i, f i x = true)] (h : ∀ i, HasCirc (f i) s) :
    HasCirc (fun x => decide (∃ i, f i x = true)) (Fintype.card ι * (s + 1)) :=
  ((HasCirc.any Finset.univ.toList fun i _ => h i).congr fun x => by rw [Bool.eq_iff_iff]; simp).mono (by simp)

/-- A map between tuples of bits has a circuit of size `s` exactly if a list of `s` gates computes it. -/
theorem hasCirc_iff_run [Finite ι] [Finite κ] {f : (ι → F2) → κ → F2} : HasCirc f s ↔ ∃ C : Gates ι κ s, C.run = f := by
  rw [hasCirc_iff_gates]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C.rename Sigma.fst fun k => ⟨k, ()⟩, funext fun x => (C.run_rename ..).trans
      (funext fun k => congrFun (hC x) ⟨k, ()⟩)⟩
  · rintro ⟨C, rfl⟩
    exact ⟨C.rename (fun i => ⟨i, ()⟩) Sigma.fst, fun x => C.run_rename ..⟩

theorem Gates.hasCirc_run [Finite ι] [Finite κ] (C : Gates ι κ s) : HasCirc C.run s := hasCirc_iff_run.2 ⟨C, rfl⟩

theorem Netlist.hasCirc_run [Finite ι] [Finite κ] (C : Netlist ι κ) : HasCirc C.run C.1 := C.2.hasCirc_run

end Complexity
