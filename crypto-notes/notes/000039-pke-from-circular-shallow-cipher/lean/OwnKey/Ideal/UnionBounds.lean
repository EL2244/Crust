import Shared.Complexity.Bits.Strings
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.Probability.Basic

/-! # Union bounds, and the number of circuits

An adversary that depends on an ideal primitive is handled by a union bound over all adversaries. We count them by the
length of their descriptions. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {α β Ω : Type} {p : α → Prop} {q : β → Prop} {a b t : ℕ}

/-- The union bound over a list. -/
theorem pr_exists_mem_list_le {μ : Law Ω} {bad : α → Ω → Prop} {ε : ℝ} (l : List α) (rare : ∀ x, μ.pr (bad x) ≤ ε) :
    (μ.pr fun ω => ∃ x ∈ l, bad x ω) ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ]
    exact (μ.pr_or_le ..).trans (by linarith [rare x])

/-! ## Descriptions -/

/-- Every object with the property p has a description of b bits. -/
def Describable (p : α → Prop) (b : ℕ) : Prop := ∃ decode : Str b → α, ∀ x, p x → ∃ c, decode c = x

namespace Describable

/-- The union bound over all such objects. -/
theorem union_bound (h : Describable p b) {μ : Law Ω} {bad : α → Ω → Prop}
    (rare : ∀ x, p x → μ.pr (bad x) ≤ 1 / 2 ^ (t + b)) : (μ.pr fun ω => ∃ x, p x ∧ bad x ω) ≤ 1 / 2 ^ t := by
  obtain ⟨decode, onto⟩ := h
  calc _ ≤ μ.pr fun ω => ∃ c, p (decode c) ∧ bad (decode c) ω :=
        μ.pr_mono fun ω ⟨x, both⟩ => let ⟨c, same⟩ := onto x both.1; ⟨c, by rwa [same]⟩
    _ ≤ Fintype.card (Str b) * (1 / 2 ^ (t + b)) := μ.pr_exists_le_card_mul_const fun c => by
        by_cases valid : p (decode c)
        · exact (μ.pr_mono fun _ => And.right).trans (rare _ valid)
        · exact (μ.pr_eq_zero fun _ both => valid both.1).trans_le (by positivity)
    _ = 1 / 2 ^ t := by simp [pow_add]

theorem of_finset [Nonempty α] (A : Finset α) (few : A.card ≤ 2 ^ b) (mem : ∀ x, p x → x ∈ A) : Describable p b := by
  obtain ⟨encode, injective⟩ := exists_code A (k := b) (by simpa using few)
  exact ⟨Function.extend encode Subtype.val fun _ => Classical.arbitrary α,
    fun x valid => ⟨encode ⟨x, mem x valid⟩, injective.extend_apply ..⟩⟩

/-- A description may be a tuple or a table. -/
theorem of_code [Nonempty α] {Code : Type} [Bits Code] [Faithful Code] (decode : Code → α) (short : len Code ≤ b)
    (onto : ∀ x, p x → ∃ c, decode c = x) : Describable p b := by
  classical
  have : Fintype Code := .ofInjective bits Faithful.inj
  exact .of_finset (Finset.univ.image decode)
    (Finset.card_image_le.trans (card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos short))) (by simpa using onto)

/-- Describe x first, and then y. -/
theorem andThen [Nonempty β] {r : α → β → Prop} (first : Describable p a) (onto : ∀ y, q y → ∃ x, p x ∧ r x y)
    (second : ∀ x, p x → Describable (r x) b) : Describable q (a + b) := by
  obtain ⟨decode₁, onto₁⟩ := first
  choose! decode₂ onto₂ using second
  refine ⟨fun c => decode₂ (decode₁ (left c)) (right c), fun y valid => ?_⟩
  obtain ⟨x, valid, related⟩ := onto y valid
  obtain ⟨c₁, rfl⟩ := onto₁ x valid
  obtain ⟨c₂, rfl⟩ := onto₂ _ valid y related
  exact ⟨Fin.append c₁ c₂, by simp⟩

end Describable

theorem describable_le (b : ℕ) : Describable (· ≤ b) b :=
  .of_finset (Finset.range (b + 1)) (by rw [Finset.card_range]; exact Nat.lt_two_pow_self) fun _ le =>
    Finset.mem_range.2 (Nat.lt_succ_of_le le)

/-! ## Circuits -/

variable {Q R X : Type} [Bits Q] [Bits R] [Bits X] {s S w : ℕ}

private theorem describable_wire {W : Set ((Q → R) → X → F2)} (circuit : OracleWires s W) (large : len X + 2 + s ≤ w) :
    Describable (· ∈ W) w := by
  classical
  suffices ∃ A : Finset ((Q → R) → X → F2), A.card ≤ len X + 2 + s ∧ ∀ u ∈ W, u ∈ A from
    let ⟨A, few, mem⟩ := this
    .of_finset A (few.trans (large.trans Nat.lt_two_pow_self.le)) mem
  clear large
  induction circuit with
  | start =>
    refine ⟨Finset.univ.image fun (i : Idx X ⊕ F2) _ => wire i, Finset.card_image_le.trans (by simp [card_idx]), ?_⟩
    rintro _ ⟨u, input, rfl⟩
    obtain ⟨i, rfl⟩ := mem_inputs_iff.1 input
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  | gate _ _ _ _ ih | query _ _ _ _ ih =>
    obtain ⟨A, few, mem⟩ := ih
    exact ⟨insert _ A, (Finset.card_insert_le ..).trans (Nat.succ_le_succ few),
      fun u wire => Finset.mem_insert.2 (Or.imp_right (mem u) wire)⟩

variable [Faithful Q] [Nonempty Q]

/-- A gate is described by an operation and two wires, or else by the wires of a query and a position in the answer. -/
private def decodeGate (wire : Str w → (Q → R) → X → F2) :
    (F2 → F2 → F2) × Str w × Str w × (Idx Q → Str w) × Hot (Option (Idx R)) → (Q → R) → X → F2
  | (op, a, b, _, none), O, x => op (wire a O x) (wire b O x)
  | (_, _, _, query, some j), O, x => bit j (O (Function.invFun bits fun i => wire (query i) O x))

private theorem describable_gates (le : s ≤ S) (large : len X + len R + S + 5 ≤ w) :
    Describable (OracleWires (Q := Q) (R := R) (X := X) s) (S * ((len Q + 3) * w)) := by
  induction s generalizing S with
  | zero => exact ⟨fun _ => (fun u _ => u) '' inputs X, fun _ circuit => ⟨0, by cases circuit; rfl⟩⟩
  | succ s ih =>
    obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
    choose! wire name named using fun W (circuit : OracleWires (Q := Q) (R := R) (X := X) s W) =>
      describable_wire (w := w) circuit (by omega)
    rw [Nat.succ_mul S]
    refine (ih (by omega) (by omega)).andThen (r := fun W W' => ∃ c, insert (decodeGate (wire W) c) W = W')
      (fun _ circuit => ?_) fun W _ => .of_code (fun c => insert (decodeGate (wire W) c) W) ?_ fun _ => id
    · cases circuit with
      | @gate _ W u v op circuit left right =>
        refine ⟨W, circuit, (op, name W u, name W v, 0, none), congrArg (insert · W) (funext₂ fun O x => ?_)⟩
        simp only [decodeGate, named W circuit u left, named W circuit v right]
      | @query _ W query j circuit wires =>
        refine ⟨W, circuit, (0, 0, 0, fun i => name W fun O x => bit i (query O x), some j),
          congrArg (insert · W) (funext₂ fun O x => ?_)⟩
        simp only [decodeGate, named W circuit _ (wires _)]
        exact congrArg (fun y => bit j (O y)) (Function.leftInverse_invFun Faithful.inj _)
    · simp [card_idx]
      linarith

/-- **There are few small circuits with an oracle.** Each is described by the number of its gates, the gates, and the
output. -/
theorem describable_oracleCircuit (large : len X + len R + S + 5 ≤ w) :
    Describable (fun D : (Q → R) → X → F2 => HasOracleCirc D S) (S + (S * ((len Q + 3) * w) + w)) :=
  (describable_le S).andThen (fun _ => id) fun _ le => (describable_gates le large).andThen
    (fun _ ⟨W, circuit, output⟩ => ⟨W, circuit, output ()⟩) (r := fun W D => D ∈ W) fun _ circuit =>
      describable_wire circuit (by omega)

/-- There are few small circuits. -/
theorem describable_circuit (large : len X + S + 5 ≤ w) :
    Describable (fun D : X → F2 => HasCirc D S) (S + (S * (3 * w) + w)) := by
  have described := describable_oracleCircuit (Q := Unit) (R := Unit) (X := X) (S := S) (w := w) (by simpa using large)
  rw [len_unit] at described
  obtain ⟨decode, onto⟩ := described
  exact ⟨fun c => decode c id, fun D small => (onto _ small.hasOracleCirc).imp fun _ same => congrFun same id⟩

end OwnKey
