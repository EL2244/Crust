import FiveNGates.Background.Subcubes
import FiveNGates.Gates.GoodRegions

/-!
# Inputs that are read once (Section 9.1)

It would be best if every AND gate were a vertex of the kernel. An inner gate is the only reader of some input, which it
either passes on or switches off. If many inputs are switched off, they are hidden bits for both parties. If few are, we
can list them at little cost, set them to zero, and treat the inner gates as XOR gates. That gives the *modified*
circuit, and an input for it that is not far from uniform.
-/

noncomputable section

namespace FiveNGates.Snipping

open Finset Real Classical

variable {n : ℕ} {D : Drawing n} (K : Snipping D) (C : Circuit D) {t t' : BitString n} {g : D.Gate} {i : Bool}
  {w : D.Wire}

/-- The set `M(t)` of the snipped inputs that their gates ignore. -/
def switchedOff (t : BitString n) : Finset (Fin n) :=
  {x ∈ K.inputs | ∃ g i, D.arg g i = .input x ∧
    C.opAt g i 1 (C.val t (D.arg g (!i))) = C.opAt g i 0 (C.val t (D.arg g (!i)))}

/-- The circuit in which no input is ever switched off. -/
def modified : Circuit D where
  op g a b :=
    if K.ReadOnce (D.arg g false) then a + C.op g 0 b
    else if K.ReadOnce (D.arg g true) then b + C.op g a 0
    else C.op g a b

/-- The inputs that are switched off, if they are few. -/
def listed (t : BitString n) : Finset (Fin n) :=
  if #(K.switchedOff C t) < (n : ℝ) / 10 ^ 9 then K.switchedOff C t else ∅

/-- The input for the modified circuit. -/
def modifiedInput (t : BitString n) : BitString n := fun x => if x ∈ K.listed C t then 0 else t x

theorem mem_switchedOff {x : Fin n} (hx : x ∈ K.inputs) (eq : D.arg g i = .input x) :
    x ∈ K.switchedOff C t ↔ C.opAt g i 1 (C.val t (D.arg g (!i))) = C.opAt g i 0 (C.val t (D.arg g (!i))) := by
  simp only [switchedOff, mem_filter, hx, true_and, ← eq, D.arg_inj]
  exact ⟨by rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h, fun h => ⟨g, i, ⟨rfl, rfl⟩, h⟩⟩

theorem opAt_modified (h : K.ReadOnce (D.arg g i)) (a b : F2) : (K.modified C).opAt g i a b = a + C.opAt g i 0 b := by
  have := h.not_other
  cases i <;> simp_all [modified, Circuit.opAt]

theorem op_modified (h : ∀ i, ¬K.ReadOnce (D.arg g i)) : (K.modified C).op g = C.op g := by simp [modified, h]

theorem isModified : K.IsModified (K.modified C) := fun g i h a b => by simp [K.opAt_modified C h]

variable {C} in
/-- Changes to the inner gates and their inputs go unnoticed if they leave the outputs of these gates as they are. -/
theorem val_eq_of_inner_gates {C' : Circuit D} (inputs : ∀ x ∉ K.switchedOff C t, t' x = t x)
    (outer : ∀ g, (∀ i, ¬K.ReadOnce (D.arg g i)) → C'.op g = C.op g)
    (inner : ∀ g i, ∀ x ∈ K.inputs, D.arg g i = .input x →
      C'.opAt g i (t' x) (C.val t (D.arg g (!i))) = C.opAt g i (t x) (C.val t (D.arg g (!i))))
    (hw : ¬K.ReadOnce w) : C'.val t' w = C.val t w := by
  induction w using D.induction with
  | input x =>
    rw [C'.val_input, C.val_input, inputs x fun off => ?_]
    obtain ⟨hx, g, i, eq, -⟩ := mem_filter.1 off
    exact hw (eq ▸ readOnce_arg.2 ⟨x, hx, eq⟩)
  | gate g ih =>
    by_cases h : ∃ i, K.ReadOnce (D.arg g i)
    · obtain ⟨i, h⟩ := h
      obtain ⟨x, hx, eq⟩ := readOnce_arg.1 h
      rw [C'.val_gate_at _ g i, C.val_gate_at _ g i, ih _ h.not_other, eq, C'.val_input, C.val_input, inner g i x hx eq]
    · rw [not_exists] at h
      rw [C'.val_gate, C.val_gate, outer g h, ih _ (h _), ih _ (h _)]
  | branch k b ih => rw [C'.val_branch, C.val_branch, ih (by simp [ReadOnce])]

/-- Inputs that are switched off affect nothing. -/
theorem val_eq_of_mem_subcube (h : t' ∈ subcube (K.switchedOff C t) t) (hw : ¬K.ReadOnce w) :
    C.val t' w = C.val t w := by
  refine K.val_eq_of_inner_gates (mem_subcube.1 h) (fun _ _ => rfl) (fun g i x hx eq => ?_) hw
  by_cases off : x ∈ K.switchedOff C t
  · exact (by decide : ∀ φ : F2 → F2, φ 1 = φ 0 → ∀ a b, φ a = φ b) (C.opAt g i · _)
      ((K.mem_switchedOff C hx eq).1 off) _ _
  · rw [mem_subcube.1 h x off]

theorem switchedOff_eq_of_mem_subcube (h : t' ∈ subcube (K.switchedOff C t) t) :
    K.switchedOff C t' = K.switchedOff C t :=
  filter_congr fun x hx => exists₂_congr fun g i => and_congr_right fun eq => by
    rw [K.val_eq_of_mem_subcube C h (readOnce_arg.2 ⟨x, hx, eq⟩).not_other]

/-- If few inputs are switched off, the modified circuit on the modified input does what the circuit does. -/
theorem val_modified (few : #(K.switchedOff C t) < (n : ℝ) / 10 ^ 9) (hw : ¬K.ReadOnce w) :
    (K.modified C).val (K.modifiedInput C t) w = C.val t w := by
  have input (x) : K.modifiedInput C t x = if x ∈ K.switchedOff C t then 0 else t x := by
    simp only [modifiedInput, listed, ite_eq_left few]
  refine K.val_eq_of_inner_gates (fun x on => by rw [input, ite_eq_right on]) (fun _ => K.op_modified C)
    (fun g i x hx eq => ?_) hw
  rw [K.opAt_modified C (readOnce_arg.2 ⟨x, hx, eq⟩)]
  simp only [input, K.mem_switchedOff C hx eq]
  exact (by decide : ∀ (φ : F2 → F2) (a), (if φ 1 = φ 0 then 0 else a) + φ 0 = φ a) (C.opAt g i · _) _

/-- The modified input is at most `2 ^ (ε n)` times as likely as a uniform one to do anything. -/
theorem pr_modifiedInput_le (A : BitString n → Prop) :
    (law (K.modifiedInput C)).pr A ≤ 2 ^ (n / 10 ^ 9 : ℝ) * (unif (BitString n)).pr A := by
  have same (t) : K.listed C (K.modifiedInput C t) = K.listed C t := by
    rw [listed, K.switchedOff_eq_of_mem_subcube C (t := t), listed]
    exact mem_subcube.2 fun x on => ite_eq_right (by unfold listed; split_ifs <;> simp [on])
  have cover : ({t | A (K.modifiedInput C t)} : Finset _) ⊆
      ({s | A s} : Finset _).biUnion fun s => subcube (K.listed C s) s :=
    fun t ht => mem_biUnion.2 ⟨K.modifiedInput C t, by simpa using ht,
      mem_subcube.2 fun x on => (ite_eq_right (same t ▸ on)).symm⟩
  rw [pr_law, pr_unif, pr_unif, ← mul_div_assoc, mul_comm, ← nsmul_eq_mul]
  refine div_le_div_of_nonneg_right ((Nat.cast_le.2 ((card_le_card cover).trans card_biUnion_le)).trans ?_)
    (Nat.cast_nonneg _)
  rw [Nat.cast_sum]
  refine sum_le_card_nsmul _ _ _ fun s _ => (card_subcube _ _).trans_le (rpow_le_rpow_of_exponent_le one_le_two ?_)
  unfold listed
  split_ifs with few
  · exact few.le
  · rw [card_empty, Nat.cast_zero]
    positivity

/-- The wires that decide whether an input is switched off. -/
def switches : Set D.Wire := {w | ∃ g i, ¬IsAffine (C.op g) ∧ K.ReadOnce (D.arg g i) ∧ w = D.arg g (!i)}

/-- The list of the inputs that are switched off gives the bits on the switches. -/
theorem val_eq_of_mem_switches (same : K.switchedOff C t' = K.switchedOff C t) (hw : w ∈ K.switches C) :
    C.val t' w = C.val t w := by
  obtain ⟨g, i, and, ⟨-, x, hx, eq⟩, rfl⟩ := hw
  have iff := (K.mem_switchedOff C hx eq (t := t')).symm.trans (same ▸ K.mem_switchedOff C hx eq (t := t))
  unfold Circuit.opAt at iff
  generalize C.op g = op, C.val t' _ = b', C.val t _ = b at and iff ⊢
  clear eq
  decide +kernel +revert

/-- A party that holds the inner gates never gives away their inputs. -/
theorem not_readOnce_of_given {R : Set D.Vertex} (shared : K.shared ⊆ R) (given : w ∈ D.exposed R ∪ K.switches C) :
    ¬K.ReadOnce w := by
  obtain (rfl | outside) | ⟨g, i, -, h, rfl⟩ := given
  · simp [ReadOnce, Drawing.head, Drawing.output, Port.vertex]
  · exact fun h => outside (shared ⟨w, h, .inr rfl⟩)
  · exact h.not_other

/-- A region that is terse in the modified circuit hides `ε n` bits in the original one, even if the party gives away
the switches as well. -/
theorem hides_of_isTerse {R : Set D.Vertex} (shared : K.shared ⊆ R) (large : √n + 2 ≤ n / 10 ^ 9)
    (terse : (K.modified C).IsTerse R (law (K.modifiedInput C))) :
    Hides (C.view (D.exposed R ∪ K.switches C)) (n / 10 ^ 9) := by
  obtain ⟨S, most, views⟩ := terse
  let view := C.view (D.exposed R ∪ K.switches C)
  let modifiedView := (K.modified C).view (D.exposed R)
  have secret (w) := K.not_readOnce_of_given C (w := w) shared
  -- If many inputs are switched off, the view leaves a large subcube.
  have many (t) (small : #(part view t) < (2 : ℝ) ^ (n / 10 ^ 9 : ℝ)) : #(K.switchedOff C t) < (n : ℝ) / 10 ^ 9 := by
    rw [← rpow_lt_rpow_left_iff one_lt_two, ← card_subcube _ t]
    exact (Nat.cast_le.2 (card_le_card fun t' h => mem_part.2
      (C.view_eq_iff.2 fun w hw => K.val_eq_of_mem_subcube C h (secret w hw)))).trans_lt small
  -- If few are, the view is determined by their list and by the view in the modified circuit.
  let T (t : BitString n) := #(K.switchedOff C t) < (n : ℝ) / 10 ^ 9 ∧ K.modifiedInput C t ∈ S
  let label (t : BitString n) := (K.switchedOff C t, modifiedView (K.modifiedInput C t))
  have determines (t t') (h : T t) (h' : T t') (same : label t' = label t) : view t' = view t := by
    obtain ⟨list, same⟩ := Prod.mk.inj same
    refine C.view_eq_iff.2 fun w hw => hw.elim (fun exposed => ?_) (K.val_eq_of_mem_switches C list)
    rw [← K.val_modified C h.1 (secret w hw), ← K.val_modified C h'.1 (secret w hw)]
    exact (K.modified C).view_eq_iff.1 same w exposed
  -- There are far fewer such labels than inputs, so few inputs lie in small parts.
  have labels : #(({M | #M < (n : ℝ) / 10 ^ 9} : Finset (Finset (Fin n))) ×ˢ S.image modifiedView) ≤
      (2 : ℝ) ^ (n / 10 ^ 7 + (n - n / 10 ^ 6 + 1) : ℝ) := by
    rw [card_product, Nat.cast_mul, rpow_add two_pos]
    exact mul_le_mul (card_small_sets_le n) views (Nat.cast_nonneg _) (rpow_nonneg zero_le_two _)
  have few := pr_small_part_le (T := T) label labels
    (fun t h => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h.1⟩, mem_image_of_mem _ h.2⟩) determines (n / 10 ^ 9)
  replace few := few.trans (rpow_le_rpow_of_exponent_le (z := -√n - 1 - 1) one_le_two (by linarith [sqrt_nonneg n]))
  rw [rpow_sub_one two_ne_zero, rpow_sub_one two_ne_zero] at few
  rw [pr_law] at most
  refine (Law.pr_le_add _ fun t small => ?_).trans ((add_le_add few most).trans_eq (by ring))
  exact (Classical.em _).imp_left fun mem => ⟨⟨many t small, mem⟩, small⟩

variable {C} in
/-- **Lemma 9.2, the protocol with shares.** Good regions for the modified circuit give a sumset decomposition for the
original one. Each party gives away the switches, as well as what ends outside its region. -/
theorem hasSumsetDecomposition_of_goodRegions {f : BitString n → F2} (computes : C.Computes f)
    (large : √n + 2 ≤ n / 10 ^ 9) (good : K.HasGoodRegions (K.modified C) (law (K.modifiedInput C))) :
    HasSumsetDecomposition f (1 / 10 ^ 9) := by
  obtain ⟨R, shared, disjoint, terse⟩ := good
  refine ⟨_, computes.isSumsetDecomposition (fun ς => D.exposed (R ς) ∪ K.switches C) (fun _ => .inl (.inl rfl))
    (fun g and ς i => ?_) fun ς => one_div_mul_eq_div _ (n : ℝ) ▸ K.hides_of_isTerse C (shared ς) large (terse ς)⟩
  by_cases inner : ∃ j, K.ReadOnce (D.arg g j)
  · -- One argument of an inner AND gate is a switch, which neither party keeps secret.
    obtain ⟨j, h⟩ := inner
    obtain rfl | rfl : i = j ∨ i = !j := by cases i <;> cases j <;> simp
    exacts [.inr (.inr ⟨g, _, and, h, rfl⟩), .inl (.inr ⟨g, _, and, h, rfl⟩)]
  · -- Any other AND gate is one of the modified circuit, and so lies outside one of the regions.
    have stays : (K.modified C).IsAnd (.gate g) := by rwa [Circuit.IsAnd, K.op_modified C (not_exists.1 inner)]
    exact (D.arg_exposed (disjoint _ stays) ς i).imp .inl .inl

end FiveNGates.Snipping
