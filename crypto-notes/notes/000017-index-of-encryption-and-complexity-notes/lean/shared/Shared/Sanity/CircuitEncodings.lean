import Shared.Complexity.Bits.Affine
import Shared.Complexity.Bits.Binary
import Shared.Complexity.Bits.Coeff
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Circuit.OnBits
import Shared.Complexity.PolyTime.Bridge
import Shared.Cryptography.Definitions.Encodings
import Shared.Cryptography.ExtraGates.Indist
import Shared.Cryptography.ExtraGates.Rules
import Shared.Cryptography.Spaces

/-!
# Tests of circuits on encoded data

These theorems test `Bits`, `HasCirc`, `HasCircWith`, `IndistWith` and the descriptions `Gates` and `Netlist`. They show what a
circuit gets at no cost and what it pays for, what the choice of an encoding decides, and how long a description is.
-/

noncomputable section

namespace Complexity.Sanity.CircuitEncodings

open Cryptography Filter Finset

variable {ι κ α β X Y : Type}

/-! ## What is free and what costs a gate -/

/-- Going back through a circuit of cost `n`, a set of wires is settled by at most `n` more input wires than it has members. -/
theorem settled_by_inputs {G : Cryptography.GateSet} {A S : Set (X → F2)} {n : ℕ} (h : AddGatesWith G A n S)
    (W : Finset (X → F2)) (sub : ↑W ⊆ S) : ∃ W' : Finset (X → F2), ↑W' ⊆ A ∧ W'.card ≤ W.card + n ∧
      ∀ x y, (∀ w ∈ W', w x = w y) → ∀ w ∈ W, w x = w y := by
  classical
  have back {S : Set (X → F2)} {g : X → F2} {W : Finset (X → F2)} (sub : ↑W ⊆ insert g S) (args : Finset (X → F2))
      (mem : ↑args ⊆ S) (fn : ∀ x y, (∀ a ∈ args, a x = a y) → g x = g y) :
      ∃ V : Finset (X → F2), ↑V ⊆ S ∧ V.card ≤ W.card + (args.card - 1) ∧
        ∀ x y, (∀ w ∈ V, w x = w y) → ∀ w ∈ W, w x = w y := by
    by_cases hg : g ∈ W
    · refine ⟨W.erase g ∪ args, ?_, ?_, fun x y e w hw => ?_⟩
      · intro w hw
        rcases mem_union.1 hw with hw | hw
        exacts [(sub (mem_of_mem_erase hw)).resolve_left (ne_of_mem_erase hw), mem hw]
      · have := card_union_le (W.erase g) args
        have := card_erase_of_mem hg
        have := card_pos.2 ⟨g, hg⟩
        omega
      · by_cases e' : w = g
        exacts [e' ▸ fn x y fun a ha => e a (mem_union_right _ ha), e w (mem_union_left _ (mem_erase.2 ⟨e', hw⟩))]
    · exact ⟨W, fun w hw => (sub hw).resolve_left fun e => hg (e ▸ hw), by omega, fun _ _ e => e⟩
  induction h generalizing W with
  | start => exact ⟨W, sub, le_rfl, fun _ _ e => e⟩
  | @gate n S a b op _ ha hb ih =>
    obtain ⟨V, hV, small, eq⟩ := back sub {a, b} (by simp [Set.insert_subset_iff, ha, hb])
      fun x y e => by rw [e a (by simp), e b (by simp)]
    obtain ⟨W', h1, h2, h3⟩ := ih V hV
    have := card_le_two (a := a) (b := b)
    exact ⟨W', h1, by omega, fun x y e => eq x y (h3 x y e)⟩
  | @extra n S w k g a neg _ _ ha ih =>
    obtain ⟨V, hV, small, eq⟩ := back sub (univ.image a) (by simpa [Set.range_subset_iff] using ha)
      fun x y e => congrArg g (funext fun i => by rw [e (a i) (by simp)])
    obtain ⟨W', h1, h2, h3⟩ := ih V hV
    have : (univ.image a).card ≤ k := card_image_le.trans (by simp)
    exact ⟨W', h1, by omega, fun x y e => eq x y (h3 x y e)⟩

/-- **Reading is not free.** A circuit of cost `s`, with any extra gates, reads at most `s` bits more than it writes. -/
theorem reads_few_bits {G : Cryptography.GateSet} [Bits X] [Bits Y] {f : X → Y} {s : ℕ}
    (h : HasCircWith G f s) : ∃ T : Finset (Idx X), T.card ≤ len Y + s ∧
      ∀ x y, (∀ i ∈ T, bit i x = bit i y) → bits (f x) = bits (f y) := by
  classical
  obtain ⟨n, hn, S, hS, hf⟩ := h
  obtain ⟨W, sub, small, eq⟩ := settled_by_inputs hS (univ.image fun j x => bit j (f x)) (by
    simpa [Set.range_subset_iff] using hf)
  let place (w : X → F2) : Option (Idx X) := if h : ∃ i, bit i = w then some h.choose else none
  refine ⟨(W.image place).eraseNone, ?_, fun x y e => funext fun j => eq x y (fun w hw => ?_) _ (mem_image_of_mem _ (mem_univ j))⟩
  · have := (card_eraseNone_le (W.image place)).trans card_image_le
    have : (univ.image fun j x => bit j (f x)).card ≤ len Y := card_image_le.trans (card_idx (α := Y)).le
    omega
  · by_cases h : ∃ i, bit i = w
    · rw [← h.choose_spec]
      exact e _ (mem_eraseNone.2 (mem_image.2 ⟨w, hw, dite_eq_left h⟩))
    · obtain ⟨c, rfl⟩ := (sub hw).resolve_left h
      rfl

section
variable [Bits X] [Bits Y] [Bits α] [Bits β] {s : ℕ}

/-- A map takes no gates exactly if every output bit is an input bit or a constant. -/
theorem hasCirc_zero_iff {f : X → Y} : HasCirc f 0 ↔ IsProj f := by
  refine ⟨fun ⟨n, hn, S, hS, hf⟩ => ?_, fun h => h.hasCirc⟩
  obtain rfl := Nat.le_zero.1 hn
  cases hS
  exact hf

/-- The negation of one bit takes exactly one gate. -/
theorem hasCirc_not_iff : HasCirc (fun b : F2 => b + 1) s ↔ 1 ≤ s := by
  refine ⟨fun h => Nat.pos_of_ne_zero fun e => ?_, fun le => (IsProj.id.op (· + ·) (IsProj.const 1)).mono le⟩
  rcases hasCirc_zero_iff.1 (e ▸ h) () with ⟨i, e⟩ | ⟨c, e⟩
  · exact absurd (congrFun e 0) (by decide : (0 : F2) ≠ 0 + 1)
  · exact absurd ((congrFun e 0).symm.trans (congrFun e 1)) (by decide : (0 + 1 : F2) ≠ 1 + 1)

/-- Gates are shared between outputs: five are enough for the full adder. -/
theorem hasCirc_fullAdder :
    HasCirc (fun p : F2 × F2 × F2 => (p.1 + p.2.1 + p.2.2, p.1 * p.2.1 + p.1 * p.2.2 + p.2.1 * p.2.2)) 5 := by
  have half : HasCirc (fun p : F2 × F2 × F2 => p.1 + p.2.1) 1 := IsProj.op (· + ·) (by fun_prop) (by fun_prop)
  have sum : HasCirc (fun q : (F2 × F2 × F2) × F2 => q.2 + q.1.2.2) 1 := IsProj.op (· + ·) (by fun_prop) (by fun_prop)
  have both : HasCirc (fun q : (F2 × F2 × F2) × F2 => q.1.1 * q.1.2.1) 1 := IsProj.op (· * ·) (by fun_prop) (by fun_prop)
  have carry : HasCirc (fun q : (F2 × F2 × F2) × F2 => q.2 * q.1.2.2) 1 := IsProj.op (· * ·) (by fun_prop) (by fun_prop)
  exact (half.share (sum.prodMk (both.op (· + ·) carry))).congr fun p => Prod.ext rfl (by ring)

end

/-- A function that is an input of a circuit is its whole table. An entry at a fixed place is free, and a look-up at a place that
is part of the input needs as many gates as there are entries, less one. -/
theorem lookup_cost {n s : ℕ} : (∀ a, HasCirc (fun T : Str n → F2 => T a) 0) ∧
    (HasCirc (fun p : (Str n → F2) × Str n => p.1 p.2) s → 2 ^ n ≤ s + 1) := by
  classical
  refine ⟨fun a => (IsProj.apply a).hasCirc, fun h => ?_⟩
  obtain ⟨T, small, eq⟩ := reads_few_bits (h.with (G := noGates))
  have mem (a : Str n) : Sum.inl ⟨a, ()⟩ ∈ T := by
    by_contra hi
    have := congrFun (eq (0, a) (Pi.single a 1, a) ?_) ()
    · simp [bits] at this
    · rintro (⟨b, u⟩ | i) hT
      · exact (Pi.single_eq_of_ne (M := fun _ => F2) (fun e : b = a => hi (e ▸ hT)) 1).symm
      · rfl
  have := card_le_card_of_injOn (s := univ) (t := T) (fun a : Str n => Sum.inl ⟨a, ()⟩) (fun a _ => mem a)
    fun a _ b _ e => congrArg Sigma.fst (Sum.inl.inj e)
  simp at this small
  omega

/-! ## The encoding is part of a statement -/

section
variable {s : ℕ}

/-- A circuit sees nothing but the bits: inputs with the same bits have the same value, if values are determined by their bits. -/
theorem eq_of_bits_eq [Bits α] [Bits β] [Faithful β] {f : α → β} (h : HasCirc f s) {x y : α} (e : bits x = bits y) :
    f x = f y :=
  let ⟨_, _, hF⟩ := h.exists_on_bits
  Faithful.inj ((hF x).symm.trans ((congrArg _ e).trans (hF y)))

/-- A circuit for a map into `β` always writes the bits of an element. One that may write other strings is covered at
the price of a circuit that repairs them. -/
theorem exists_typed_of_repair [Bits α] [Bits β] {t : ℕ} {F : α → Idx β → F2} {repair : (Idx β → F2) → β} (hF : HasCirc F s)
    (cheap : HasCirc repair t) (keeps : ∀ y, repair (bits y) = y) :
    ∃ A : α → β, HasCirc A (t + s) ∧ ∀ x y, F x = bits y → A x = y :=
  ⟨_, cheap.comp hF, fun _ y e => (congrArg repair e).trans (keeps y)⟩

end

section
variable [Bits X] [Bits Y]

/-- `Bits` does not ask for an injective encoding. If the outputs have no bits, every function is free. -/
theorem free_into_empty_encoding {Z : Type} (f : X → Z) : @HasCirc X Z _ (.comap fun _ => ()) f 0 :=
  ⟨0, le_rfl, _, .start, fun j => j.elim⟩

/-- If the inputs have no bits, any two laws are indistinguishable at every size. -/
theorem indist_of_empty_encoding {Z : Type} (G : Cryptography.GateSet) (S : ℕ) (μ ν : Law Z) :
    @IndistWith G Z (.comap fun _ => ()) S 0 μ ν := by
  letI : Bits Z := .comap fun _ => ()
  intro D hD
  obtain ⟨T, -, eq⟩ := reads_few_bits hD
  have const (x y) : D x = D y := Faithful.inj (eq x y fun i => i.elim)
  rcases isEmpty_or_nonempty Z with _ | ⟨⟨z⟩⟩
  · obtain ⟨I, _, p, x, -, total, -⟩ := μ.isAverage
    haveI : IsEmpty I := ⟨fun i => isEmptyElim (x i)⟩
    simp at total
  · rw [show D = fun _ => D z from funext (const · z)]
    by_cases e : D z = 1 <;> simp [e]

/-- An encoding can hide work: if it lists `f x` beside `x`, then `f` is free. -/
theorem free_from_rich_encoding (f : X → Y) : @HasCirc X Y (.comap fun x => (x, f x)) _ f 0 :=
  ⟨0, le_rfl, _, .start, fun j => .inl ⟨.inr j, rfl⟩⟩

end

/-- The output of a circuit must be the encoding of an element on every input. So a map into a subset that fixes the members of
the subset decides membership with `2 n` more gates. -/
theorem output_in_subset_decides {n s : ℕ} {p : Str n → Prop} [DecidablePred p] {A : Str n → Subtype p} (h : HasCirc A s)
    (fixes : ∀ x, p x → (A x).1 = x) : HasCirc (fun x => decide (p x)) (s + 2 * n) := by
  have value : HasCirc (fun x => (A x).1) s := h
  refine ((value.decideEq (IsProj.id.hasCirc (s := 0))).mono (by simp)).congr fun x => decide_eq_decide.2 ?_
  exact ⟨fixes x, fun e => e ▸ (A x).2⟩

/-! ## Extra gates -/

/-- An extra gate of weight `w` with `k` arguments is available at cost `w + k`. -/
theorem extra_gate {G : Cryptography.GateSet} {w k : ℕ} {g : Str k → F2} (h : G w k g) : HasCircWith G g (w + k) :=
  hasCircWith_F2.2 ⟨_, (Nat.zero_add _).le, _,
    .extra w k g (fun i x => x i) 0 .start h fun i => bit_mem_inputs (α := Str k) (Sigma.mk i ()), by simp⟩

section
variable [Bits α] [Bits β] {G : Cryptography.GateSet}

/-- Whatever the extra gates, only copies of input bits and constants are computed at no cost. -/
theorem hasCircWith_zero_iff {f : α → β} : HasCircWith G f 0 ↔ IsProj f := by
  refine ⟨fun ⟨n, hn, S, hS, h⟩ j => ?_, IsProj.with⟩
  have free : ∀ {n S}, AddGatesWith G (inputs α) n S → n = 0 → S ⊆ inputs α := by
    intro n S hS
    induction hS with
    | start => exact fun _ => subset_rfl
    | gate => exact nofun
    | extra w k g a neg _ _ _ ih =>
      intro zero
      obtain rfl : k = 0 := by omega
      exact Set.insert_subset (.inr ⟨g nofun, funext fun _ => congrArg g (funext nofun)⟩) (ih (by omega))
  exact free hS (by omega) (h j)

end

/-- With all gates, indistinguishability at size `n` is statistical closeness, for strings of `n` bits. -/
theorem indistWith_all_iff {n : ℕ} {ε : ℝ} {μ ν : Law (Str n)} : IndistWith (fun _ _ _ => True) n ε μ ν ↔ Close ε μ ν := by
  classical
  refine ⟨fun h E => ?_, fun h => h.indistWith⟩
  simpa using h (fun x => if E x then 1 else 0) ((extra_gate (w := 0) trivial).mono (by simp))

/-- Two strings that differ are told apart without gates. -/
theorem not_indistWith_pure (G : Cryptography.GateSet) {n S : ℕ} {ε : ℝ} (small : ε < 1) {x y : Str n} (ne : x ≠ y) :
    ¬IndistWith G S ε (.pure x) (.pure y) := fun h => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have := h (· i) (IsProj.apply i).with
  rw [Law.pr_pure, Law.pr_pure] at this
  rcases F2.eq_zero_or_one (x i) with a | a <;> rcases F2.eq_zero_or_one (y i) with b | b <;> simp_all <;> linarith

/-! ## Descriptions of circuits -/

/-- A wire from a gate to itself carries zero, so a description cannot describe a loop. -/
theorem gates_loop_reads_zero (op : F2 → F2 → F2) (x : ι → F2) :
    Gates.run (κ := Unit) (s := 1) ⟨fun _ => op, fun _ => .inr (.inr 0), fun _ => .inr (.inr 0), fun _ => .inr (.inr 0)⟩ x () =
      op 0 0 := by
  simp only [Gates.run, Sum.elim_inr]
  rw [Gates.value]
  simp

/-- Gates are numbered in unary, so the description of a circuit with `s` gates has at least `s²` bits. -/
theorem sq_le_codeLength [Coded ι] [Coded κ] [Finite κ] (C : Netlist ι κ) : C.1 ^ 2 ≤ codeLength C := by
  obtain ⟨s, C⟩ := C
  have odd (n : ℕ) : ∑ i : Fin n, (2 * i.val + 1) = n ^ 2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring
  have table : s ^ 2 ≤ (enc C.op).size := by
    refine le_trans ?_ (size_enc_list ((allOf (Fin s)).map fun i => (⟨i, C.op i⟩ : Σ _, F2 → F2 → F2))).ge
    rw [← odd, List.map_map, ← List.sum_toFinset _ nodup_allOf]
    refine le_trans (le_of_eq ?_) ((sum_le_sum (f := fun i : Fin s => 2 * i.val + 1) fun i _ => ?_).trans (Nat.le_succ _))
    · exact sum_congr (by ext; simp) fun _ _ => rfl
    · change _ ≤ (enc i.val).size + _ + 1 + 1
      rw [size_enc_nat]
      omega
  rw [codeLength_eq]
  change s ^ 2 ≤ _ + ((enc C.op).size + _ + 1) + 1
  omega

/-! ## Numbers and degree -/

/-- Numbers are written with the lowest digit first, and `bin` drops the digits that do not fit. -/
theorem binary_values : num (![1, 0, 1, 1] : Fin 4 → F2) = 13 ∧ bin 4 13 = ![1, 0, 1, 1] ∧ bin 3 13 = ![1, 0, 1] := by decide

/-- The product of two bits has degree two and not one. -/
theorem degree_of_product : DegLE (fun x : Fin 2 → F2 => x 0 * x 1) 2 ∧ ¬DegLE (fun x : Fin 2 → F2 => x 0 * x 1) 1 := by
  refine ⟨.of_card_le (by simp) _, fun h => ?_⟩
  have := h.sum_eq_zero (by simp)
  revert this
  decide

/-- The product of two bits is not affine, and their sum is. -/
theorem isAffine_examples : ¬IsAffine (fun p : F2 × F2 => p.1 * p.2) ∧ IsAffine fun p : F2 × F2 => p.1 + p.2 := by
  refine ⟨fun h => ?_, by fun_prop⟩
  have even (w : F2 × F2 → F2) (hw : w ∈ affSpan (inputs (F2 × F2))) : w (0, 0) + w (1, 1) = w (0, 1) + w (1, 0) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | ⟨_ | _, rfl⟩ | ⟨c, rfl⟩
      · rfl
      · exact (by decide : (0 + 1 : F2) = 0 + 1)
      · exact (by decide : (0 + 1 : F2) = 1 + 0)
      · rfl
    | zero => rfl
    | add u v _ _ hu hv => simp only [Pi.add_apply]; linear_combination hu + hv
    | smul c u _ hu => simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hu
  exact absurd (even _ (h ())) (by decide : ¬(0 * 0 + 1 * 1 : F2) = 0 * 1 + 1 * 0)

end Complexity.Sanity.CircuitEncodings
