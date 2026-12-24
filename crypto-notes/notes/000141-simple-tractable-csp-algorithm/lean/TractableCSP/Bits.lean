import TractableCSP.Languages
import TractableCSP.SumOfRows

/-!
# Level 3 is adequate for constraints on three bits (Section 1.2)

By Schaefer's classification, which we prove, a Taylor algebra on two elements has AND, OR, the majority or x - y + z as a
term. The first three kinds are solved by 3-consistency, and for the last we add up the rows of a table.
-/

noncomputable section
namespace TractableCSP
open Finset

variable {ℓ : ℕ}

namespace Bits

abbrev Bit := ZMod 2

/-- The majority of three bits. With c = 0 it is the AND of a and b, and with c = 1 it is their OR. -/
def majority (a b c : Bit) : Bit := if a = b then a else c

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide

theorem eq_add_one_of_ne {a b : Bit} : a ≠ b → a = b + 1 := by revert a b; decide

/-! ## Schaefer's classification -/

/-- The idempotent operation of arity 3 that commutes with negation and has the values α, β, γ at 100, 010, 001. -/
def selfDual (α β γ a b c : Bit) : Bit :=
  if a = b ∧ b = c then a else if b = c then b + α else if a = c then a + β else a + γ

variable [Alg ℓ Bit]

/-- Some term defines f. -/
def IsTerm (f : Bit → Bit → Bit → Bit) : Prop := ∃ t : Term ℓ (Fin 3), ∀ x, t.realize x = f (x 0) (x 1) (x 2)

/-- If w does not commute with negation, then identifying its arguments gives AND or OR. -/
theorem and_or_of_not_selfDual {x : Fin ℓ → Bit} (same : w (fun j => x j + 1) = w x) :
    IsTerm fun a b _ => majority a b (w x) := by
  refine ⟨.app fun j => .var (if x j = 0 then 0 else 1), fun y => ?_⟩
  have identity : ∀ a : Bit, (if a = 0 then 0 else 1) = a := by decide
  have negation : ∀ a : Bit, (if a = 0 then 1 else 0) = a + 1 := by decide
  rcases bit_cases (y 0) with h0 | h0 <;> rcases bit_cases (y 1) with h1 | h1 <;>
    simp [apply_ite y, majority, h0, h1, identity, negation, same]

/-- If w commutes with negation, then a term of arity 3 is determined by three of its values. -/
theorem isTerm_selfDual (negation : IsHom fun a : Bit => a + 1) (t : Term ℓ (Fin 3)) :
    IsTerm (selfDual (t.realize ![1, 0, 0]) (t.realize ![0, 1, 0]) (t.realize ![0, 0, 1])) := by
  refine ⟨t, fun x => ?_⟩
  have shift (a : Bit) (y : Fin 3 → Bit) : a + t.realize y = t.realize fun i => y i + a := by
    rcases bit_cases a with rfl | rfl
    · simp
    · exact (add_comm _ _).trans (negation.realize t y)
  -- Every triple is constant, or is one of those three up to negation.
  rw [selfDual, shift, shift, shift]
  split_ifs
  · exact (congrArg t.realize (by revert x; decide)).trans (t.realize_const _)
  all_goals exact congrArg t.realize (by revert x; decide)

/-- If the values at 100 and 010 are 1, or all three values are 0, then we get the majority or x - y + z. -/
theorem majority_or_affine {α β γ : Bit} (values : (α = 1 ∧ β = 1) ∨ (α = 0 ∧ β = 0 ∧ γ = 0))
    (term : IsTerm (selfDual α β γ)) : IsTerm majority ∨ IsTerm fun a b c => a - b + c := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := values
  · rcases bit_cases γ with rfl | rfl
    · -- The term is the majority of x, y and not z. Substitute it for z.
      obtain ⟨t, defines⟩ := term
      have twice : ∀ a b c, selfDual 1 1 0 a b (selfDual 1 1 0 a b c) = majority a b c := by decide
      exact .inl ⟨t.subst ![.var 0, .var 1, t], fun x => by rw [Term.realize_subst, defines]; simp [defines, twice]⟩
    · exact .inr ((by decide : selfDual 1 1 1 = fun a b c => a - b + c) ▸ term)
  · exact .inl ((by decide : selfDual 0 0 0 = majority) ▸ term)

/-- **Schaefer's classification.** -/
theorem classification (taylor : TaylorAlg Bit) :
    (∃ o, IsTerm fun a b _ => majority a b o) ∨ IsTerm majority ∨ IsTerm fun a b c => a - b + c := by
  by_cases symmetric : ∃ x : Fin ℓ → Bit, w (fun j => x j + 1) = w x
  · exact .inl ⟨_, and_or_of_not_selfDual symmetric.choose_spec⟩
  have negation : IsHom fun a : Bit => a + 1 := fun x => (eq_add_one_of_ne (not_exists.1 symmetric x)).symm
  -- Split the positions into i, the zeros of x, and the other ones of x.
  have split (x : Fin ℓ → Bit) (i : Fin ℓ) (one : x i = 1) :
      IsTerm (selfDual (w fun j => if j = i then 1 else 0) (w x + 1) (w fun j => if j = i then 0 else x j)) := by
    have term := isTerm_selfDual negation (.app fun j => .var (if j = i then 0 else if x j = 0 then 1 else 2))
    rw [show w x + 1 = _ from negation x]
    convert term using 2 <;> refine congrArg w (funext fun j => ?_) <;> obtain rfl | other := eq_or_ne j i <;>
      rcases bit_cases (x j) with h | h <;> simp_all +decide
  -- Take x with w(x) = 1 and as few ones as possible, and let i be one of them.
  obtain ⟨x, wins, minimal⟩ := Set.exists_min_image {x : Fin ℓ → Bit | w x = 1} (fun x => #{j | x j = 1}) (Set.toFinite _)
    ⟨_, w_const 1⟩
  obtain ⟨i, one⟩ : ∃ i, x i = 1 := by
    by_contra! none
    exact zero_ne_one ((w_eq_of_const fun j => (bit_cases _).resolve_right (none j)).symm.trans wins)
  rcases bit_cases (w fun j => if j = i then 1 else 0) with alone | alone
  · -- None of the three parts wins alone, which is the majority.
    refine .inr (majority_or_affine (.inr ⟨alone, by rw [wins]; rfl, (bit_cases _).resolve_right fun wins => ?_⟩)
      (split x i one))
    exact (minimal _ wins).not_gt (card_lt_card ⟨fun j => by by_cases h : j = i <;> simp [h],
      fun sub => by simpa [one] using @sub i⟩)
  · -- The position i wins alone. By the Taylor identity for i, it also loses together with some others.
    obtain ⟨y, one, loses⟩ : ∃ y : Fin ℓ → Bit, y i = 1 ∧ w y = 0 := by
      obtain ⟨left, right, hl, hr, identity⟩ := taylor.2 i
      rcases bit_cases (w fun j => if left j then 1 else 0) with value | value
      · exact ⟨_, by simp [hl], value⟩
      · exact ⟨fun j => (if right j then 1 else 0) + 1, by simp [hr], by rw [← negation, ← identity, value]; rfl⟩
    exact .inr (majority_or_affine (.inl ⟨alone, by rw [loses]; rfl⟩) (split y i one))

/-! ## The three kinds of instance -/

open Classical

variable {V : Type} {d r : ℕ} {I : Multisorted r fun _ : V => Bit} {Z : Family fun _ : V => Bit}

theorem IsTerm.preserves {f : Bit → Bit → Bit → Bit} (term : IsTerm f) {R : Set (V → Bit)} (closed : Closed R)
    {x y z : V → Bit} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) : (fun v => f (x v) (y v) (z v)) ∈ R := by
  obtain ⟨t, defines⟩ := term
  have same : t.realize ![x, y, z] = fun v => f (x v) (y v) (z v) := funext fun v => by simp [defines]
  exact same ▸ closed.realize t fun i => by fin_cases i <;> assumption

/-- With AND or OR, give the dominant value o to every variable that can have it. -/
theorem solvable_of_and_or {o : Bit} (term : IsTerm fun a b _ => majority a b o) (family : StableFor d r I Z) :
    I.Solvable := by
  obtain ⟨Z, ⟨stable, satisfies⟩, closed⟩ := family.exists_closed
  let s (v : V) := if ∃ z ∈ Z {v}, z v = o then o else o + 1
  refine ⟨s, fun c => ?_⟩
  have forced (v) (hv : v ∈ I.scope c) (z) (mem : z ∈ Z (I.scope c)) : s v = o ∨ z v = s v := by
    by_cases can : ∃ z ∈ Z {v}, z v = o
    · exact .inl (ite_eq_left can)
    · exact .inr ((eq_add_one_of_ne fun h => can ⟨z, stable.value mem hv, h⟩).trans (ite_eq_right can).symm)
  have occurs (v) (hv : v ∈ I.scope c) : ∃ z ∈ Z (I.scope c), z v = s v := by
    by_cases can : ∃ z ∈ Z {v}, z v = o
    · obtain ⟨y, mem, agree⟩ := stable.extend can.choose_spec.1 (singleton_subset_iff.2 hv) (I.scope_le c)
      exact ⟨y, mem, by rw [agree v (mem_singleton_self v), can.choose_spec.2]; exact (ite_eq_left can).symm⟩
    · obtain ⟨y, mem⟩ := stable.exists_tuple (I.scope_le c)
      exact ⟨y, mem, (forced v hv y mem).resolve_left (by simp [s, can])⟩
  -- Combine one tuple for each variable of the constraint.
  obtain ⟨z, mem, agree⟩ : ∃ z ∈ Z (I.scope c), Agree (I.scope c) z s := by
    refine Finset.induction_on' (motive := fun U => ∃ z ∈ Z (I.scope c), Agree U z s) (I.scope c)
      (by simpa [Agree] using stable.exists_tuple (I.scope_le c)) fun u U hu sub _ ⟨x, hx, agree⟩ => ?_
    obtain ⟨y, hy, value⟩ := occurs u hu
    refine ⟨_, term.preserves (closed _) hx hy hy, fun v hv => ?_⟩
    have inside := insert_subset hu sub hv
    have := forced v inside x hx; have := forced v inside y hy; have := agree v
    grind [majority]
  exact I.depends c agree (satisfies c mem)

/-- On two values, 3-consistency gives an assignment of which any two values occur together. -/
theorem exists_pairwise (stable : Stable d 3 Z) (Y : Finset V) :
    ∃ s : V → Bit, ∀ U ⊆ Y, #U ≤ 2 → ∃ z ∈ Z U, Agree U z s := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨_, fun U sub _ => ⟨_, stable.restrict sub stable.nonempty.some_mem, .rfl⟩⟩
  | insert v Y _ ih =>
    obtain ⟨s, pairwise⟩ := ih
    -- If one earlier variable excluded the value 0 for v and another excluded 1, then their pair would not extend to v.
    obtain ⟨a, fits⟩ : ∃ a, ∀ W ⊆ Y, #W ≤ 1 → ∃ z ∈ Z (insert v W), z v = a ∧ Agree W z s := by
      by_contra! excluded
      choose W sub single excludes using excluded
      have pair : #(W 0 ∪ W 1) ≤ 2 := (card_union_le _ _).trans (Nat.add_le_add (single 0) (single 1))
      obtain ⟨z, mem, agree⟩ := pairwise _ (union_subset (sub 0) (sub 1)) pair
      obtain ⟨y, mem, same⟩ := stable.extend mem (subset_insert v _) ((card_insert_le _ _).trans (by omega))
      have inside : W (y v) ⊆ W 0 ∪ W 1 := by rcases bit_cases (y v) with h | h <;> simp [h]
      exact excludes (y v) y (stable.restrict (insert_subset_insert v inside) mem) rfl ((same.trans agree).mono inside)
    refine ⟨Function.update s v a, fun U sub size => ?_⟩
    by_cases hv : v ∈ U
    · obtain ⟨z, mem, rfl, agree⟩ := fits (U.erase v) (subset_insert_iff.1 sub) (by rw [card_erase_of_mem hv]; omega)
      refine ⟨z, insert_erase hv ▸ mem, fun u hu => ?_⟩
      obtain rfl | other := eq_or_ne u v
      exacts [by simp, by simpa [other, hu] using agree u]
    · obtain ⟨z, mem, agree⟩ := pairwise U ((subset_insert_iff_of_notMem hv).1 sub) size
      exact ⟨z, mem, fun u hu => by simpa [ne_of_mem_of_not_mem hu hv] using agree u hu⟩

/-- With the majority, votes extend its pairs to triples, and so on up to a whole constraint. -/
theorem solvable_of_majority [Fintype V] {I : Multisorted 3 fun _ : V => Bit} (term : IsTerm majority)
    (family : StableFor d 3 I Z) : I.Solvable := by
  obtain ⟨s, pairwise⟩ := exists_pairwise family.stable univ
  refine ⟨s, fun c => ?_⟩
  have votes (U) (sub : U ⊆ I.scope c) : ∃ z ∈ I.rel c, Agree U z s := by
    induction U using Finset.strongInduction with | _ U ih
    obtain few | many := le_or_gt #U 2
    · obtain ⟨z, mem, agree⟩ := pairwise U (subset_univ U) few
      obtain ⟨y, mem, same⟩ := family.stable.extend mem sub (I.scope_le c)
      exact ⟨y, family.satisfies c mem, same.trans agree⟩
    · obtain ⟨v₁, h₁, v₂, h₂, v₃, h₃, distinct⟩ := two_lt_card.1 many
      choose voter mem agree using fun v hv => ih _ (erase_ssubset (a := v) hv) ((erase_subset v U).trans sub)
      refine ⟨_, term.preserves (I.closed c) (mem v₁ h₁) (mem v₂ h₂) (mem v₃ h₃), fun v hv => ?_⟩
      have := agree v₁ h₁ v; have := agree v₂ h₂ v; have := agree v₃ h₃ v
      grind [majority]
  obtain ⟨z, mem, agree⟩ := votes _ subset_rfl
  exact I.depends c agree mem

/-- With x - y + z, the sum of the rows of a table modulo 2 is a solution. -/
theorem solvable_of_affine (term : IsTerm fun a b c => a - b + c) (family : StableFor d r I Z) : I.Solvable := by
  obtain ⟨stable, satisfies⟩ := family
  obtain ⟨ν, -, supported⟩ := stable.extendable ∅ _ stable.nonempty.some_mem 2 Nat.prime_two stable.two_le
  exact ⟨∑ i, ν.row i, fun c => ((supported _ (I.scope_le c)).mono (satisfies c)).sum_mem
    (Set.Nonempty.mono (satisfies c) (stable.exists_tuple (I.scope_le c))) (I.depends c)
    fun _ hx _ hy _ hz => term.preserves (I.closed c) hx hy hz⟩

end Bits

variable {D : Type} {Γ : ConstraintLanguage D}

/-- The elements of the algebra can be renamed. -/
theorem TaylorRetract.rename {A B : Type} [Alg ℓ A] (R : TaylorRetract Γ A) (e : A ≃ B) :
    ∃ _ : Alg ℓ B, Nonempty (TaylorRetract Γ B) := by
  let algebra : Alg ℓ B := ⟨fun x => e (w fun i => e.symm (x i)), by simp⟩
  have hom (x : Fin ℓ → B) : e.symm (w x) = w fun i => e.symm (x i) := e.symm_apply_apply _
  exact ⟨algebra, ⟨e.symm.toEmbedding.trans R.val, fun a => e (R.retract a), R.taylor.comp e.symm e,
    fun i x mem => by simpa [hom] using R.closed i (fun m j => e.symm (x m j)) mem, by simpa using R.preserves⟩⟩

/-- **On at most two values and with arity at most 3, an instance that is accepted at level 3 has a solution.** -/
theorem hasSolution_of_bits {V : Type} [Fintype D] [Nonempty D] [Fintype V] [DecidableEq V] {k : ℕ} {I : Instance Γ V}
    (small : Fintype.card D ≤ 2) (arity : ∀ i, Γ.arity i ≤ 3) (tractable : Tractable Γ) (level : 3 ≤ k)
    (accepts : Accepts k 2 I) : HasSolution I := by
  obtain ⟨ℓ, w₀, polymorphism, taylor⟩ := tractable
  obtain ⟨A, _, _, ⟨R⟩⟩ := exists_taylorRetract polymorphism taylor
  obtain _ | _ := subsingleton_or_nontrivial A
  · -- A constant preserves the language.
    exact R.hasSolution le_rfl arity (fun _ _ family => family.solvable_of_subsingleton level) accepts
  obtain ⟨e⟩ : Nonempty (A ≃ Bits.Bit) := Finite.card_eq.1 <| (Nat.card_zmod 2).symm ▸
    le_antisymm ((Finite.card_le_of_embedding R.val).trans (by simpa using small)) Finite.one_lt_card
  obtain ⟨_, ⟨R⟩⟩ := R.rename e
  refine R.hasSolution le_rfl arity (fun J Z family => ?_) accepts
  obtain ⟨_, term⟩ | term | term := Bits.classification R.taylor
  · exact Bits.solvable_of_and_or term (family.lower level)
  · exact Bits.solvable_of_majority term (family.lower level)
  · exact Bits.solvable_of_affine term (family.lower level)

end TractableCSP
