import SymmetricActions.Quantum.OrbitState

/-! # Assembling the group (Section 12.4)

A set of at most `2 t` points is searched by brute force. A larger set of `v` points is cut in two: we try the `2 ^ v` images
of one half, and then the halves are separate factors. The number of copies is multiplied by a polynomial at each of the
`O(n / t)` pieces. The paper also lets blocks be permuted; the solver here never asks for that. -/

noncomputable section
namespace SymmetricActions.Quantum
open Equiv Finset Complexity

variable {Ω ι : Type} {p t u R ℓ ℓ' : ℕ}

/-- The permutations that move only points of `Z`. -/
def sym (Z : Finset Ω) : Subgroup (Perm Ω) := fixingSubgroup (Perm Ω) (Z : Set Ω)ᶜ

/-- The permutations that preserve a coloring. -/
def preserving (color : Ω → ι) : Subgroup (Perm Ω) where
  carrier := {g | ∀ q, color (g q) = color q}
  one_mem' _ := rfl
  mul_mem' hg hh q := (hg _).trans (hh q)
  inv_mem' {g} hg q := (hg _).symm.trans (congrArg color (g.apply_symm_apply q))

theorem mem_sym {Z : Finset Ω} {g : Perm Ω} : g ∈ sym Z ↔ ∀ q ∉ Z, g q = q := mem_fixingSubgroup_iff _

theorem sym_mono {Y Z : Finset Ω} (h : Y ⊆ Z) : sym Y ≤ sym Z := fixingSubgroup_antitone _ _ (Set.compl_subset_compl.2 h)

theorem apply_mem_iff_of_mem_sym {Z : Finset Ω} {g : Perm Ω} (hg : g ∈ sym Z) (q : Ω) : g q ∈ Z ↔ q ∈ Z :=
  not_iff_not.1 (MulAction.mem_stabilizer_set.1 (MulAction.fixingSubgroup_le_stabilizer _ _ hg) q)

theorem sym_le_preserving {Z : Finset Ω} {color : Ω → ι} {i : ι} (h : ∀ q ∈ Z, color q = i) : sym Z ≤ preserving color := by
  intro g hg q
  by_cases hq : q ∈ Z
  · rw [h q hq, h _ ((apply_mem_iff_of_mem_sym hg q).2 hq)]
  · rw [mem_sym.1 hg q hq]

/-- The factor that one level of the recursion costs. -/
def overhead (p : ℕ) : ℕ := 2 * p + 2400

theorem one_le_overhead_pow (p ℓ : ℕ) : 1 ≤ overhead p ^ ℓ := Nat.one_le_pow _ _ (by unfold overhead; omega)

variable [Fintype Ω] [DecidableEq Ω] [Bits (Perm Ω)] [Faithful (Perm Ω)] {Q H H' : Subgroup (Perm Ω)}

/-- `H` can be searched in `R` steps for each copy, apart from the overhead of `ℓ` levels. -/
abbrev SearchableAt (p ℓ R : ℕ) (H : Subgroup (Perm Ω)) : Prop := Searchable p (overhead p ^ ℓ) (overhead p ^ ℓ * R) H

variable (Ω) in
/-- The superposition over any symmetric group can be prepared with `u` gates. -/
def Preparable (p u : ℕ) : Prop :=
  ∀ Z : Finset Ω, Yields p u (fun _ : Unit => (Set.univ : Set Unit)) fun _ => (sym Z : Set (Perm Ω))

/-- Trying all cosets, when a label in `D` tells them apart. -/
theorem SearchableAt.of_labels {R' : ℕ} (h : SearchableAt p ℓ R H') (hR : 1 ≤ R) (le : H' ≤ H) (label : Perm Ω → ι)
    (D : Finset ι) (inside : ∀ g ∈ H, label g ∈ D) (coset : ∀ g ∈ H, ∀ c ∈ H, label c = label g → g * c⁻¹ ∈ H')
    (few : D.card * R ≤ 2 * R') : SearchableAt p (ℓ + 1) R' H := by
  have (i : ι) : ∃ c ∈ H, ∀ g ∈ H, label g = i → label c = i := by
    by_cases occurs : ∃ c ∈ H, label c = i
    · exact occurs.imp fun c hc => ⟨hc.1, fun _ _ _ => hc.2⟩
    · exact ⟨1, H.one_mem, fun g hg e => (occurs ⟨g, hg, e⟩).elim⟩
  choose rep mem labeled using this
  have one := one_le_overhead_pow p ℓ
  have large : overhead p = 2 * p + 2400 := rfl
  refine ((h.mono (K' := overhead p ^ (ℓ + 1)) (by rw [pow_succ]; nlinarith) le_rfl).of_cosets (by rw [pow_succ]; nlinarith)
    (Nat.mul_pos one hR) le (D.image rep) (by simp [mem]) fun g hg =>
      ⟨_, mem_image_of_mem rep (inside g hg), coset g hg _ (mem _) (labeled _ g hg rfl)⟩).mono le_rfl ?_
  calc _ = overhead p ^ ℓ * (1200 * ((D.image rep).card * R)) := by ring
    _ ≤ overhead p ^ ℓ * (overhead p * R') := Nat.mul_le_mul_left _ <| by
      nlinarith [Nat.mul_le_mul_right R (card_image_le (s := D) (f := rep))]
    _ = _ := by ring

/-- Adding a class `Y` to a group `Q` that fixes it. -/
theorem SearchableAt.add_class {Y : Finset Ω} (first : SearchableAt p ℓ R (sym Y)) (rest : SearchableAt p ℓ' R Q)
    (prepare : Preparable Ω p u) (hu : u < R) (hY : sym Y ≤ H) (hQ : Q ≤ H) (fixes : ∀ b ∈ Q, ∀ q ∈ Y, b q = q)
    (preserves : ∀ g ∈ H, ∀ q, g q ∈ Y ↔ q ∈ Y)
    (outside : ∀ g ∈ H, ∀ b : Perm Ω, (∀ q, b q = if q ∈ Y then q else g q) → b ∈ Q) : SearchableAt p (ℓ + ℓ' + 1) R H := by
  have large : overhead p = 2 * p + 2400 := rfl
  have le {k : ℕ} (h : k ≤ ℓ + ℓ') : overhead p ^ k * R ≤ overhead p ^ (ℓ + ℓ') * R :=
    Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by omega) h)
  have more : R ≤ overhead p ^ (ℓ + ℓ') * R := Nat.le_mul_of_pos_left R (one_le_overhead_pow ..)
  refine ((first.mono le_rfl (le (by omega))).product (rest.mono le_rfl (le (by omega))) (one_le_overhead_pow ..)
    (one_le_overhead_pow ..) (by omega) ((prepare Y).mono (by omega)) hY hQ (fun b hb a ha => ?_) fun g hg => ?_).mono ?_ ?_
  · exact Perm.Disjoint.commute fun q => (em (q ∈ Y)).symm.imp (mem_sym.1 ha q) (fixes b hb q)
  · let b := Perm.ofSubtype (p := (· ∉ Y)) (g.subtypePerm fun q => (preserves g hg q).not)
    have hb (q) : b q = if q ∈ Y then q else g q := by
      split_ifs with h
      exacts [Perm.ofSubtype_apply_of_not_mem _ (not_not.2 h), Perm.ofSubtype_apply_of_mem (p := (· ∉ Y)) _ h]
    refine ⟨g * b⁻¹, mem_sym.2 (g.surjective.forall.2 fun q hq => congrArg g (b.symm_apply_eq.2 ?_)), b, outside g hg b hb, by simp⟩
    rw [hb, ite_eq_right (mt (preserves g hg q).2 hq)]
  · calc _ = overhead p ^ (ℓ + ℓ') * 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc _ = overhead p ^ (ℓ + ℓ') * 500 * R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- **One class of `v` points costs `4 ^ v`,** times the cost `R` of a piece. -/
theorem searchable_sym [Nonempty Ω] (prepare : Preparable Ω p u) (hu : u < R) (ht : 1 ≤ t) (piece : Fintype.card Ω ^ (2 * t) ≤ R)
    (Z : Finset Ω) : ∃ ℓ, (ℓ + 2) * t ≤ 3 * max Z.card t ∧ SearchableAt p ℓ (4 ^ Z.card * R) (sym Z) := by
  have more (v : ℕ) : R ≤ 4 ^ v * R := Nat.le_mul_of_pos_left R (by positivity)
  induction hv : Z.card using Nat.strong_induction_on generalizing Z with | _ v ih
  by_cases small : v ≤ 2 * t
  · refine ⟨1, by omega, SearchableAt.of_labels (ℓ := 0) (R := 1) Searchable.bot le_rfl bot_le (fun g (q : Z) => g q) univ
      (by simp) (fun g hg c hc e => Subgroup.mem_bot.2 (mul_inv_eq_one.2 (Equiv.ext fun q => ?_))) ?_⟩
    · by_cases hq : q ∈ Z
      exacts [(congrFun e ⟨q, hq⟩).symm, (mem_sym.1 hg q hq).trans (mem_sym.1 hc q hq).symm]
    · have := (Nat.pow_le_pow_right (Fintype.card_pos (α := Ω)) small).trans (piece.trans (more v))
      simp [hv]
      omega
  obtain ⟨Y, sub, half⟩ := exists_subset_card_eq (s := Z) (n := v / 2) (by omega)
  have other : (Z \ Y).card = v - v / 2 := by have := card_sdiff_add_card_eq_card sub; omega
  obtain ⟨ℓ, few, first⟩ := ih _ (by omega) Y half
  obtain ⟨ℓ', few', rest⟩ := ih _ (by omega) (Z \ Y) other
  have halves : SearchableAt p (ℓ + ℓ' + 1) (4 ^ (v - v / 2) * R) (sym Z ⊓ preserving (· ∈ Y)) := by
    refine .add_class (first.mono le_rfl (by gcongr <;> omega)) rest prepare (hu.trans_le (more _))
      (le_inf (sym_mono sub) (sym_le_preserving fun _ => eq_true))
      (le_inf (sym_mono sdiff_subset) (sym_le_preserving fun _ h => eq_false (mem_sdiff.1 h).2))
      (fun b hb q hq => mem_sym.1 hb q (by simp [hq])) (fun g hg q => (hg.2 q).to_iff) fun g hg b hb => mem_sym.2 fun q hq => ?_
    rw [hb]
    split_ifs with h
    exacts [rfl, mem_sym.1 hg.1 q (by simpa [h] using hq)]
  refine ⟨ℓ + ℓ' + 1 + 1, by simp only [add_mul] at *; omega, halves.of_labels (by have := more (v - v / 2); omega) inf_le_left
    (fun g => ({q | g q ∈ Y} : Finset Ω)) Z.powerset
    (fun g hg => mem_powerset.2 fun q hq => (apply_mem_iff_of_mem_sym hg q).1 (sub (mem_filter.1 hq).2))
    (fun g hg c hc e => ⟨(sym Z).mul_mem hg ((sym Z).inv_mem hc),
      fun q => by simpa using (Finset.ext_iff.1 e (c⁻¹ q)).symm⟩) ?_⟩
  rw [card_powerset, hv, ← mul_assoc, ← mul_assoc, show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
  exact Nat.mul_le_mul_right R (Nat.pow_le_pow_right two_pos (by omega))

/-- **Many classes cost no more than the largest one** (Theorem 12.1). -/
theorem searchable_preserving [Nonempty Ω] [Fintype ι] [DecidableEq ι] (prepare : Preparable Ω p u) (hu : u < R) (ht : 1 ≤ t)
    (piece : Fintype.card Ω ^ (2 * t) ≤ R) {m : ℕ} (color : Ω → ι) (small : ∀ i, #{q | color q = i} ≤ m) :
    ∃ ℓ, ℓ * t ≤ 3 * (Fintype.card Ω + Fintype.card ι * t) ∧ SearchableAt p ℓ (4 ^ m * R) (preserving color) := by
  have more : R ≤ 4 ^ m * R := Nat.le_mul_of_pos_left R (by positivity)
  suffices some : ∀ D : Finset ι, ∃ ℓ, ℓ * t ≤ 3 * ∑ i ∈ D, (#{q | color q = i} + t) ∧
      SearchableAt p ℓ (4 ^ m * R) (preserving color ⊓ sym {q | color q ∈ D}) by
    obtain ⟨ℓ, few, search⟩ := some univ
    rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (by simp)] at few
    exact ⟨ℓ, by simpa using few, by rwa [inf_of_le_left fun g _ => mem_sym.2 (by simp)] at search⟩
  intro D
  induction D using Finset.induction_on with
  | empty =>
    have trivial : preserving color ⊓ sym {q | color q ∈ (∅ : Finset ι)} = ⊥ :=
      bot_unique fun g hg => Subgroup.mem_bot.2 (Equiv.ext fun q => mem_sym.1 hg.2 q (by simp))
    exact ⟨0, by simp, trivial ▸ Searchable.bot.mono le_rfl (by rw [pow_zero]; omega)⟩
  | insert i D hi ih =>
    obtain ⟨ℓ, few, first⟩ := searchable_sym prepare hu ht piece {q | color q = i}
    obtain ⟨ℓ', few', rest⟩ := ih
    refine ⟨ℓ + ℓ' + 1, by rw [add_mul] at few; rw [sum_insert hi, add_mul, add_mul]; omega,
      .add_class (first.mono le_rfl (by have := small i; gcongr)) rest prepare (by omega)
      (le_inf (sym_le_preserving fun _ h => (mem_filter.1 h).2) (sym_mono fun q => by simp +contextual))
      (inf_le_inf_left _ (sym_mono fun q => by simp +contextual))
      (fun b hb q hq => mem_sym.1 hb.2 q (by simpa [(mem_filter.1 hq).2] using hi)) (fun g hg q => by simp [hg.1 q])
      fun g hg b hb => ⟨fun q => ?_, mem_sym.2 fun q hq => ?_⟩⟩ <;> rw [hb] <;> split_ifs with h
    exacts [rfl, hg.1 q, rfl, mem_sym.1 hg.2 q (by simp_all)]

end SymmetricActions.Quantum
