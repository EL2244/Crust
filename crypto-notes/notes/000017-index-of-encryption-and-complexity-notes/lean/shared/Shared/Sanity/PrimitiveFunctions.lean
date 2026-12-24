import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Circuit.OnBits
import Shared.Cryptography.Definitions.Encodings
import Shared.Cryptography.Pseudorandom.Basic
import Shared.Cryptography.Sanity
import Shared.Cryptography.Spaces
import Shared.Probability.Independence

/-! # Encodings, one-way functions, hash functions and pseudorandom functions

This file tests `bitsOfInjective` and the encodings of subsets, bijections and unions, `OneWay`, `OneWayFamily`,
`OneWayFunctionExists`, `CollisionResistant`, `Pseudorandom`, `PRF`, `WeakPRF`, `PRP`, `StrongPRP` and `Puncturable.Secure`.
Most notions are met by one example and missed by another, neighbouring notions are separated, and the sizes and key lengths
at which a notion holds for every function, or for none, are marked. -/

noncomputable section
namespace Cryptography.Sanity.PrimitiveFunctions
open Complexity Filter Function Matrix

variable {K X Y : Type} {S : ℕ} {ε : ℝ}

/-- A circuit without gates only copies input bits and constants. -/
theorem isProj_of_no_gates {X Y : Type} [Bits X] [Bits Y] {f : X → Y} (h : HasCirc f 0) : IsProj f := by
  obtain ⟨n, le, W, gates, out⟩ := h
  obtain rfl := Nat.le_zero.1 le
  cases gates
  exact out

/-- A probability over a small uniform space is found by counting. -/
theorem pr_of_card {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] {a b : ℕ}
    (ha : (Finset.univ.filter E).card = a) (hb : Fintype.card Ω = b) : (unif Ω).pr E = a / b := by
  rw [pr_unif, ha, hb]

/-- A nonzero linear form is 0 on half of a group. -/
theorem pr_linear_eq_zero [AddCommGroup X] [Finite X] {φ : X → F2} (add : ∀ x y, φ (x + y) = φ x + φ y)
    (onto : Surjective φ) : ((unif X).pr fun x => φ x = 0) = 1 / 2 := by
  simpa using pr_eq_of_unif (law_of_surjective (AddMonoidHom.mk' φ add) onto) 0

/-! ## Encodings -/

section
variable {Z : Type} [Bits Y]

/-- Distinct elements are written as distinct strings, if that holds for the type in which they are written. -/
theorem faithful_bitsOfInjective [Faithful Y] {f : X → Y} (h : Function.Injective f) : @Faithful X (bitsOfInjective f h) :=
  @Faithful.mk X (bitsOfInjective f h) fun _ _ eq => h (Faithful.inj eq)

/-- The bits determine a member of a subset, a bijection and an element of a disjoint union, if they determine the elements
of the underlying types. -/
theorem faithful_encodings [Faithful Y] :
    (∀ p : Y → Prop, Faithful (Subtype p)) ∧ (∀ [Finite X], Faithful (X ≃ Y)) ∧ ∀ [Bits X] [Faithful X], Faithful (X ⊕ Y) :=
  ⟨fun _ => faithful_bitsOfInjective Subtype.val_injective, faithful_bitsOfInjective DFunLike.coe_injective,
    faithful_bitsOfInjective (by rintro (_ | _) (_ | _) <;> simp)⟩

/-- A member of a subset takes as many bits as an element of the whole type, a bijection as many as its table, and an
element of a disjoint union has room for both sides, each with a flag. -/
theorem len_encodings : (∀ p : Y → Prop, len (Subtype p) = len Y) ∧
    (∀ [Fintype X], len (X ≃ Y) = Fintype.card X * len Y) ∧ ∀ [Bits X], len (X ⊕ Y) = 1 + len X + (1 + len Y) :=
  ⟨fun _ => rfl, len_fun (α := Y), (len_prod (α := Option X) (β := Option Y)).trans (by rw [len_option, len_option])⟩

/-- The map that defines an encoding is free, and so is its inverse. If a bijection encodes its own domain, then it is
inverted without gates, however hard that is in another encoding. -/
theorem not_oneWay_in_own_encoding [Finite X] [Nonempty X] (f : X ≃ Y)
    (h : @OneWay X Y (bitsOfInjective f f.injective) _ _ _ f 0 ε) : 1 ≤ ε := by
  letI := bitsOfInjective f f.injective
  refine h.one_le (g := f.symm) (IsProj.hasCirc fun j => ?_) (by simp)
  show (fun y => bit (α := Y) j (f (f.symm y))) ∈ inputs Y
  simpa only [f.apply_symm_apply] using bit_mem_inputs (α := Y) j

/-- An attacker whose outputs must lie in a subset loses little if membership has a small circuit: it tests its output, and
replaces an invalid one by a fixed member. -/
theorem hasCirc_into_subtype [Bits Z] {p : Y → Prop} [DecidablePred p] {A : Z → Y} {T : ℕ} (hA : HasCirc A S)
    (test : HasCirc (fun y => decide (p y)) T) (default : Subtype p) :
    ∃ B : Z → Subtype p, HasCirc B (S + (T + 3 * len Y)) ∧ ∀ z, p (A z) → (B z).val = A z := by
  have keep : HasCirc (fun y => if p y then y else default.val) (T + 3 * len Y) :=
    (HasCirc.ifThenElse test (IsProj.id.hasCirc (s := 0)) ((IsProj.const default.val).hasCirc (s := 0))).mono (by omega)
  refine ⟨fun z => ⟨if p (A z) then A z else default.val, by split_ifs with h; exacts [h, default.2]⟩, ?_, fun z h => ite_eq_left h⟩
  exact (keep.comp hA).mono (Nat.add_comm ..).le

end

/-- A circuit reads the value of a bijection at a fixed point without any gate. -/
theorem isProj_equiv_apply [Finite X] [Bits Y] (x : X) : IsProj fun π : X ≃ Y => π x :=
  fun j => bit_mem_inputs (α := X ≃ Y) (Sigma.mk x j)

/-- The class `Bits` does not ask that bits determine elements. If there are no bits, all laws look alike, so a claim about
a type with an arbitrary instance needs `Faithful`. -/
theorem indist_of_no_bits (μ ν : Law X) : @Indist X ⟨Empty, fun i => i.elim⟩ S 0 μ ν := by
  letI : Bits X := ⟨Empty, fun i => i.elim⟩
  intro D hD
  obtain ⟨F, -, eq⟩ := hD.exists_on_bits
  obtain ⟨x₀⟩ := μ.nonempty
  have same (x : X) : D x = D x₀ := by
    have : bits x = bits x₀ := funext fun i : Empty => i.elim
    exact (congrFun (eq x) ()).symm.trans ((congrFun (congrArg F this) ()).trans (congrFun (eq x₀) ()))
  by_cases h : D x₀ = 1 <;> simp [same, h]

/-! ## One-way functions -/

/-- A negation costs a gate, so a circuit without gates inverts it no better than by guessing. One-wayness at a size below
the cost of the function itself says nothing about hardness. -/
theorem oneWay_negation : OneWay (fun x : F2 => x + 1) 0 (1 / 2) := fun A hA => by
  rcases isProj_of_no_gates hA () with ⟨_, h⟩ | ⟨c, h⟩
  · obtain rfl : A = fun y => y := h.symm
    rw [pr_of_card (a := 0) (b := 2) _ (by decide) (by decide)]
    norm_num
  · obtain rfl : A = fun _ => c := h.symm
    rw [pr_of_card (a := 1) (b := 2) _ (by clear h hA; revert c; decide) (by decide)]
    norm_num

/-- One gate undoes the negation of a bit. -/
theorem not_oneWay_negation (h : OneWay (fun x : F2 => x + 1) 1 ε) : 1 ≤ ε :=
  h.one_le (g := fun y => y + 1) (IsProj.op (fun y _ => y + 1) .id .id) (by decide)

/-- A family with a single index is a single function, since a circuit may depend on the index. -/
theorem oneWayFamily_pure [Bits K] [Bits X] [Bits Y] [Finite X] [Nonempty X] (k : K) (f : K → X → Y) :
    OneWayFamily (.pure k) f S ε ↔ OneWay (f k) S ε :=
  ⟨fun h A hA => h (fun p => A p.2) (hA.comp_proj IsProj.id.snd),
    fun h A hA => h (fun y => A (k, y)) (hA.comp_proj ((IsProj.const k).prodMk .id))⟩

/-- The index of a family is public: a one-time pad by the index is removed by one gate. -/
theorem not_oneWayFamily_pad (h : OneWayFamily (unif F2) (fun k x : F2 => x + k) 1 ε) : 1 ≤ ε := by
  have inverts : ∀ k x : F2, k + (x + k) + k = x + k := by decide
  simpa [inverts] using h (fun p => p.1 + p.2) (IsProj.op (· + ·) IsProj.id.fst IsProj.id.snd)

/-- A circuit can remember two preimages. -/
theorem two_div_card_le_of_oneWay [Bits X] [Bits Y] [Faithful Y] [Fintype X] [Nontrivial X] {f : X → Y}
    (h : OneWay f (3 * len X) ε) : 2 / Fintype.card X ≤ ε := by
  classical
  have two : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.one_lt_card
  by_cases const : ∀ x x', f x = f x'
  · obtain ⟨x₀⟩ : Nonempty X := inferInstance
    have := h (fun _ => x₀) (IsProj.const x₀).hasCirc
    rw [Law.pr_eq_one _ fun x => const _ _] at this
    exact (div_le_one_of_le₀ two (by positivity)).trans this
  · obtain ⟨a, b, j, ha, hb⟩ : ∃ a b j, bit j (f a) = 1 ∧ bit j (f b) = 0 := by
      by_contra none
      refine const fun x x' => Faithful.inj (funext fun j => ?_)
      rcases F2.eq_zero_or_one (bit j (f x)) with hx | hx <;> rcases F2.eq_zero_or_one (bit j (f x')) with hx' | hx'
      exacts [hx.trans hx'.symm, (none ⟨x', x, j, hx', hx⟩).elim, (none ⟨x, x', j, hx, hx'⟩).elim, hx.trans hx'.symm]
    have ne : a ≠ b := fun e => by simp [e, hb] at ha
    have key := h (fun y => if bit j y = 1 then a else b) ((((IsProj.id.bit j).hasCirc (s := 0)).ite
      ((IsProj.const a).hasCirc (s := 0)) ((IsProj.const b).hasCirc (s := 0))).mono (by omega))
    refine le_trans ?_ (le_trans ((unif X).pr_mono (E := fun x => x = a ∨ x = b) ?_) key)
    · rw [Law.pr_or_of_disjoint _ fun x e e' => ne (e.symm.trans e'), pr_unif_eq, pr_unif_eq]
      exact le_of_eq (by ring)
    · rintro x (rfl | rfl)
      · simp [ha]
      · simp [hb]

/-- In `OneWayFunctionExists` the parameter is the length of the input. So no efficient function is one-way at the size `2 ^ n`. -/
theorem not_oneWayFunctionExists_exponential : ¬OneWayFunctionExists (AtSize (2 ^ ·)) := by
  rintro ⟨m, f, -, h⟩
  obtain ⟨n, h, large⟩ := (h.and (eventually_ge_atTop 4)).exists
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have size : 3 * len (Str n) ≤ 2 ^ n := by
    simp only [len_fun, Fintype.card_fin, len_F2, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' large
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_add]
    omega
  have := two_div_card_le_of_oneWay (f := f n) fun A hA => h A (hA.mono size)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [div_le_div_iff_of_pos_right (by positivity)] at this
  norm_num at this

/-! ## Collisions -/

/-- An injective function is collision resistant, so the claim that it shrinks its input is needed. -/
theorem collisionResistant_of_injective [Bits K] [Bits X] (keys : Law K) {h : K → X → Y} (inj : ∀ k, Injective (h k)) :
    CollisionResistant keys h S 0 := fun _ _ => (keys.pr_eq_zero fun k e => e.1 (inj k e.2)).le

/-- Without a key there is no collision resistance: a circuit can remember a collision. -/
theorem not_collisionResistant_pure [Bits K] [Bits X] {k : K} {h : K → X → Y} (secure : CollisionResistant (.pure k) h S ε)
    (collides : ¬Injective (h k)) : 1 ≤ ε := by
  obtain ⟨x, x', same, ne⟩ := not_injective_iff.1 collides
  have := secure (fun _ => (x, x')) (IsProj.const _).hasCirc
  rwa [Law.pr_eq_one_iff.2 (by simpa using ⟨ne, same⟩)] at this

/-- If a keyed function shrinks its input, then `ε` is at least `1 / |X| ^ 2`, since some fixed pair collides that often. -/
theorem collisionResistant_lower_bound [Bits K] [Bits X] [Fintype X] [Fintype Y] {keys : Law K} {h : K → X → Y}
    (secure : CollisionResistant keys h S ε) (shrinks : Fintype.card Y < Fintype.card X) :
    1 ≤ Fintype.card X ^ 2 * ε := by
  have all : keys.pr (fun k => ∃ p : X × X, p.1 ≠ p.2 ∧ h k p.1 = h k p.2) = 1 := keys.pr_eq_one fun k =>
    let ⟨x, x', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (h k) shrinks
    ⟨(x, x'), ne, same⟩
  have := keys.pr_exists_le_card_mul_const fun p : X × X => secure (fun _ => p) (IsProj.const p).hasCirc
  rwa [all, Fintype.card_prod, Nat.cast_mul, ← sq] at this

/-- A circuit that holds a collision for every key always wins, so the property is computational. -/
theorem not_collisionResistant_table [Bits K] [Faithful K] [Fintype K] [Bits X] [Fintype X] [Fintype Y] {keys : Law K}
    {h : K → X → Y} (secure : CollisionResistant keys h (Fintype.card K * (len K + 4 * len X)) ε)
    (shrinks : Fintype.card Y < Fintype.card X) : 1 ≤ ε := by
  choose x x' ne same using fun k => Fintype.exists_ne_map_eq_of_card_lt (h k) shrinks
  have := secure (fun k => (x k, x' k)) ((HasCirc.table _).mono (le_of_eq (by rw [len_prod]; ring)))
  rwa [keys.pr_eq_one fun k => ⟨ne k, same k⟩] at this

/-! ## Generators -/

/-- Repeating the seed doubles its length, and one gate notices. -/
theorem repetition_not_pseudorandom {n : ℕ} (h : Pseudorandom (law fun x : Str (n + 1) => (x, x)) 1 ε) : 1 / 2 ≤ ε := by
  have := Indist.accept h (D := fun p => p.1 0 + p.2 0) (IsProj.op (· + ·) (by fun_prop) (by fun_prop)) 0
  rw [pr_linear_eq_zero (φ := fun p : Str (n + 1) × Str (n + 1) => p.1 0 + p.2 0) (fun x y => by simp; ring)
    fun b => ⟨(fun _ => b, 0), by simp⟩, pr_law, Law.pr_eq_one _ fun x => CharTwo.add_self_eq_zero _] at this
  exact le_trans (by norm_num) this

/-- Every generator that stretches its seed is broken by a circuit that holds the table of its range. -/
theorem pseudorandom_lower_bound [Fintype K] [Nonempty K] [Bits Y] [Faithful Y] [Fintype Y] [Nonempty Y] {G : K → Y}
    (h : Pseudorandom (law G) (Fintype.card Y * (len Y + 2)) ε) : 1 - Fintype.card K / Fintype.card Y ≤ ε := by
  classical
  have := h (fun y => if ∃ k, y = G k then 1 else 0) ((HasCirc.table _).mono (by simp))
  rw [pr_law, Law.pr_eq_one _ fun k => ite_eq_left ⟨k, rfl⟩] at this
  refine le_trans ?_ ((le_abs_self _).trans this)
  gcongr
  refine le_trans (Law.pr_mono _ (E' := fun y => ∃ k, y = G k) fun y e => by simpa using e) ?_
  exact ((unif Y).pr_exists_le_card_mul_const fun k => (pr_unif_eq (G k)).le).trans_eq (mul_one_div _ _)

/-! ## Pseudorandom functions -/

/-- A uniform function, with its whole table as the key, is a perfect PRF. The length of the key is a separate claim. -/
theorem prf_table {X Y : Type} [Bits X] [Finite X] [Bits Y] [Finite Y] [Nonempty Y] : PRF (fun f : X → Y => f) S 0 :=
  OracleIndist.refl _

/-- A key that is shorter than the table leaves a PRF open to large circuits. -/
theorem not_prf_at_every_size {K X Y : Type} [Fintype K] [Nonempty K] [Bits X] [Fintype X] [DecidableEq X] [Bits Y] [Faithful Y]
    [Fintype Y] [Nonempty Y] (F : K → X → Y) : ∃ S, ∀ ε, PRF F S ε → 1 - Fintype.card K / Fintype.card (X → Y) ≤ ε :=
  ⟨_, fun _ h => pseudorandom_lower_bound (h.pseudorandom (x := fun x => x) (fun _ _ e => e) le_rfl)⟩

/-- A linear function is not pseudorandom: one query, at 0, tells it from a random function. -/
theorem linear_not_prf {n : ℕ} (h : PRF (fun k x : Str n => k ⬝ᵥ x) 1 ε) : 1 / 2 ≤ ε := by
  have := h (fun O => O 0) ((HasOracleCirc.queryBit ()).comp_proj (IsProj.const 0))
  rw [pr_law, Law.pr_eq_zero _ fun k => by simp,
    (unif _).pr_congr (F := fun O : Str n → F2 => ¬O 0 = 0) fun O => by generalize O 0 = b; revert b; decide, Law.pr_not,
    pr_linear_eq_zero (φ := fun O : Str n → F2 => O 0) (fun _ _ => rfl) fun b => ⟨fun _ => b, rfl⟩] at this
  exact le_trans (by norm_num) this

section
variable [Bits X] [Finite X] [Bits Y] [Finite Y] [Nonempty Y]

/-- Without examples, every function is weakly pseudorandom. -/
theorem weakPRF_zero [Finite K] [Nonempty K] [Nonempty X] (F : K → X → Y) : WeakPRF F 0 S 0 :=
  .of_eq (Subsingleton.elim _ _)

end

/-- The zero function is not a weak PRF, even with one example and no gates. -/
theorem not_weakPRF_zero (h : WeakPRF (fun (_ : Unit) (_ : F2) => (0 : F2)) 1 0 ε) : 1 / 2 ≤ ε := by
  have := h (fun v => (v 0).2) (IsProj.hasCirc (IsProj.apply 0).snd)
  simp only [examples, Law.pr_bind, pr_law, ex_law] at this
  rw [← pr_unif_prod (Ξ := F2 → F2) (Ω := Fin 1 → F2) fun p => p.1 (p.2 0) = 1,
    pr_of_card (Ω := (F2 → F2) × (Fin 1 → F2)) (a := 4) (b := 8) _ (by decide) (by decide)] at this
  norm_num at this
  linarith

/-- A function that ignores its input is not even weakly pseudorandom: two examples and one gate suffice. -/
theorem constant_not_weakPRF [Bits X] [Fintype X] [Nonempty X] (h : WeakPRF (fun (k : F2) (_ : X) => k) 2 1 ε) :
    (1 - 1 / Fintype.card X) / 2 ≤ ε := by
  classical
  have := Indist.accept h (D := fun p => (p 0).2 + (p 1).2) (IsProj.op (· + ·) (by fun_prop) (by fun_prop)) 0
  have real : ((law fun (k : F2) (_ : X) => k).bind (examples 2)).pr (fun p => (p 0).2 + (p 1).2 = 0) = 1 :=
    ((unif F2).ex_congr fun k => (unif _).pr_eq_one fun _ => CharTwo.add_self_eq_zero _).trans (Law.ex_const _ _)
  have ideal : ((unif (X → F2)).bind (examples 2)).pr (fun p => (p 0).2 + (p 1).2 = 0) ≤ (1 + 1 / Fintype.card X) / 2 := by
    have equal : ((unif (Fin 2 → X)).pr fun x => x 0 = x 1) = 1 / Fintype.card X := by
      rw [← pr_unif_equiv (finTwoArrowEquiv X).symm, pr_unif_prod]
      exact ((unif X).ex_congr fun a => ((unif X).pr_congr fun b => eq_comm).trans (pr_unif_eq a)).trans (Law.ex_const _ _)
    refine (Law.ex_comm (unif (X → F2)) (unif (Fin 2 → X)) _).trans_le ?_
    refine ((unif (Fin 2 → X)).ex_mono (ψ := fun x => if x 0 = x 1 then 1 else 1 / 2) fun x => ?_).trans ?_
    · split_ifs with e
      · exact Law.pr_le_one (unif (X → F2)) fun f => f (x 0) + f (x 1) = 0
      · exact (pr_linear_eq_zero (φ := fun f : X → F2 => f (x 0) + f (x 1)) (fun _ _ => by simp; ring)
          fun b => ⟨Pi.single (x 0) b, by simp [Ne.symm e]⟩).le
    · rw [Law.ex_ite, equal]
      exact le_of_eq (by ring)
  rw [real] at this
  linarith [le_abs_self (1 - ((unif (X → F2)).bind (examples 2)).pr fun p => (p 0).2 + (p 1).2 = 0)]

section
variable [Bits X] [Fintype X] [DecidableEq X] (x₀ : X)

/-- A uniform function that is set to zero at one known point is a weak PRF, since random examples rarely meet the point. -/
theorem weakPRF_with_known_value (q : ℕ) [Nonempty X] :
    WeakPRF (fun f : X → F2 => Function.update f x₀ 0) q S (q / Fintype.card X) := by
  refine Close.indist (Close.bind (unif (X → F2)) (f := fun f => examples q (Function.update f x₀ 0)) fun f =>
    (close_map_map (unif (Fin q → X)) _ _).mono ?_)
  refine le_trans (Law.pr_mono _ (E' := fun x : Fin q → X => ∃ i, x i = x₀) fun x ne => ?_) ?_
  · by_contra none
    exact ne (funext fun i => by rw [Function.update_of_ne fun e => none ⟨i, e⟩])
  · refine (Law.pr_exists_le_card_mul_const _ (p := 1 / Fintype.card X) fun i => ?_).trans (by simp [div_eq_mul_inv])
    rw [unif_fun]
    exact ((Law.pr_pi_apply (fun _ => unif X) i (· = x₀)).trans (pr_unif_eq x₀)).le

/-- A uniform function that is set to zero at one known point is not a PRF, since one chosen query finds the point. -/
theorem not_prf_with_known_value (h : PRF (fun f : X → F2 => Function.update f x₀ 0) 1 ε) : 1 / 2 ≤ ε := by
  have := (h.pseudorandom (x := fun _ : Unit => x₀) (fun _ _ _ => rfl) (S' := 0) (by simp)) (fun y => y ())
    (IsProj.hasCirc (.apply ()))
  rw [pr_law, Law.pr_eq_zero _ (by simp), pr_of_card (a := 1) (b := 2) _ (by decide) (by decide)] at this
  norm_num at this
  linarith

end

/-! ## Pseudorandom permutations -/

/-- A uniform permutation is a perfect PRP and a perfect strong PRP. -/
theorem prp_table {X : Type} [Bits X] [Finite X] :
    PRP (fun π : Equiv.Perm X => π) S 0 ∧ StrongPRP (fun π : Equiv.Perm X => π) S 0 :=
  ⟨OracleIndist.refl _, OracleIndist.refl _⟩

/-- A cipher that does nothing is not a pseudorandom permutation. -/
theorem identity_not_prp {n : ℕ} (h : PRP (fun _ : Unit => Equiv.refl (Str (n + 1))) 1 ε) : 1 / 2 ≤ ε := by
  classical
  have := h (fun O => O 0 0)
    ((HasOracleCirc.queryBit (Q := Str (n + 1)) (R := Str (n + 1)) (Sigma.mk 0 ())).comp_proj (IsProj.const 0))
  have uniform : (law fun π : Equiv.Perm (Str (n + 1)) => π 0) = unif _ :=
    law_eq_unif_of_symm fun a b => ⟨Equiv.mulLeft (Equiv.swap a b), fun π => by simp [Equiv.swap_apply_eq_iff]⟩
  rw [pr_law, pr_law, Law.pr_eq_zero _ fun _ => by simp, pr_unif_comp uniform fun y => y 0 = 1,
    (unif _).pr_congr (F := fun y : Str (n + 1) => ¬y 0 = 0) fun y => by generalize y 0 = b; revert b; decide, Law.pr_not,
    pr_linear_eq_zero (φ := fun y : Str (n + 1) => y 0) (fun _ _ => rfl) fun b => ⟨fun _ => b, rfl⟩] at this
  exact le_trans (by norm_num) this

/-- A PRP is compared with a permutation, and a PRF with a function: on one bit, a uniform permutation is not a PRF. -/
theorem not_prf_permutation (h : PRF (fun π : Equiv.Perm F2 => ⇑π) 3 ε) : 1 / 2 ≤ ε := by
  have := (h.pseudorandom (x := fun b : F2 => b) (fun _ _ e => e) (S' := 1) (by simp)) (fun y => y 0 + y 1)
    (IsProj.op (· + ·) (.apply 0) (.apply 1))
  rw [pr_law, pr_of_card (a := 2) (b := 2) _ (by decide) (by decide),
    pr_of_card (a := 2) (b := 4) _ (by decide) (by decide)] at this
  norm_num at this
  linarith

section
variable [Bits X] [Finite X]

/-- The attacker on a strong pseudorandom permutation does reach the inverse. -/
theorem prp_symm_of_strongPRP [Finite K] [Nonempty K] {E : K → Equiv.Perm X} (h : StrongPRP E S ε) :
    PRP (fun k => (E k).symm) S ε := fun D hD => by
  have := h (fun O => D fun x => O (false, x)) <| ((hD.subst_local (Γ := Unit)
    (sim := fun (O : Bool × X → X) _ x => O (false, x))
    (fun j => (HasOracleCirc.queryBit j).comp_proj ((IsProj.const false).prodMk IsProj.id.snd)) one_pos).comp_proj
      (f := fun u : Unit => (u, u)) (by fun_prop)).mono (by omega)
  rwa [← law_comp (law_inv (Ω := Equiv.Perm X)) fun π => ⇑π]

end

/-- A cipher on two bits: add the second bit to the first, and then add the key to both. -/
def twoBitCipher (k : F2) : Equiv.Perm (F2 × F2) :=
  ⟨fun x => (x.1 + x.2 + k, x.2 + k), fun y => (y.1 + y.2, y.2 + k), by revert k; decide, by revert k; decide⟩

/-- Each bit that the cipher outputs is uniform, so one oracle gate does not tell it from a uniform permutation. -/
theorem prp_twoBitCipher : PRP twoBitCipher 1 0 := by
  rintro D ⟨s, le, W, wires, out⟩
  have out : (fun O (_ : Unit) => D O) ∈ W := out ()
  have constant {w : (F2 × F2 → F2 × F2) → Unit → F2} (h : w ∈ (fun w _ => w) '' inputs Unit) : ∃ c, w = fun _ _ => c := by
    obtain ⟨v, -, rfl⟩ := h
    exact ⟨v (), rfl⟩
  have fixed {c : F2} (h : (fun O (_ : Unit) => D O) = fun _ _ => c) :
      |((law fun k => ⇑(twoBitCipher k)).pr fun O => D O = 1) -
        (law fun π : Equiv.Perm (F2 × F2) => ⇑π).pr fun O => D O = 1| ≤ 0 := by
    obtain rfl : D = fun _ => c := funext fun O => congrFun (congrFun h O) ()
    by_cases hc : c = 1 <;> simp [hc]
  cases wires with
  | start => exact fixed (constant out).choose_spec
  | gate op earlier ha hb =>
    obtain rfl : _ = 0 := Nat.le_zero.1 (Nat.le_of_succ_le_succ le)
    cases earlier
    obtain ⟨a, rfl⟩ := constant ha
    obtain ⟨b, rfl⟩ := constant hb
    exact out.elim fixed fun h => fixed (constant h).choose_spec
  | query q j earlier hq =>
    obtain rfl : _ = 0 := Nat.le_zero.1 (Nat.le_of_succ_le_succ le)
    cases earlier
    refine out.elim (fun h => ?_) fun h => fixed (constant h).choose_spec
    obtain ⟨a, ha⟩ := constant (hq (.inl ()))
    obtain ⟨b, hb⟩ := constant (hq (.inr ()))
    obtain rfl : q = fun _ _ => (a, b) :=
      funext₂ fun O u => Prod.ext (congrFun (congrFun ha O) u) (congrFun (congrFun hb O) u)
    obtain rfl : D = fun O => bit j (O (a, b)) := funext fun O => congrFun (congrFun h O) ()
    rw [pr_law, pr_law]
    rcases j with _ | _
    · show |(unif F2).pr (fun k => (twoBitCipher k (a, b)).1 = 1) -
        (unif (Equiv.Perm (F2 × F2))).pr fun π => (π (a, b)).1 = 1| ≤ 0
      rw [pr_of_card (a := 1) (b := 2) _ (by clear * -; revert a b; decide) (by decide),
        pr_of_card (a := 12) (b := 24) _ (by clear * -; revert a b; decide +kernel) (by simp [Fintype.card_perm, Nat.factorial])]
      norm_num
    · show |(unif F2).pr (fun k => (twoBitCipher k (a, b)).2 = 1) -
        (unif (Equiv.Perm (F2 × F2))).pr fun π => (π (a, b)).2 = 1| ≤ 0
      rw [pr_of_card (a := 1) (b := 2) _ (by clear * -; revert a b; decide) (by decide),
        pr_of_card (a := 12) (b := 24) _ (by clear * -; revert a b; decide +kernel) (by simp [Fintype.card_perm, Nat.factorial])]
      norm_num

/-- One oracle gate for the inverse does tell the cipher apart, so a strong PRP asks for more than a PRP. -/
theorem not_strongPRP_twoBitCipher (h : StrongPRP twoBitCipher 1 ε) : 1 / 2 ≤ ε := by
  have := h (fun O => (O (false, 0, 0)).1)
    ((HasOracleCirc.queryBit (Q := Bool × F2 × F2) (R := F2 × F2) (Sum.inl ())).comp_proj (IsProj.const (false, 0, 0)))
  rw [idealPermutation, pr_law, pr_law, pr_of_card (a := 0) (b := 2) _ (by decide) (by decide),
    pr_of_card (a := 12) (b := 24) _ (by decide +kernel) (by simp [Fintype.card_perm, Nat.factorial])] at this
  norm_num at this
  linarith

/-! ## Puncturable functions -/

/-- The table of a random function, with one entry erased. -/
def erasedTable (X Y : Type) [DecidableEq X] [Zero Y] : Puncturable (X → Y) (X → Y) X Y where
  eval k := k
  puncture k x := update k x 0
  evalPunctured k := k
  correct _ _ _ ne := update_of_ne ne _ _

/-- The table with the entry erased is a perfectly secure puncturable function. -/
theorem erasedTable_secure [Finite X] [DecidableEq X] [Bits Y] [Finite Y] [Zero Y] : (erasedTable X Y).Secure S 0 := fun x => by
  have indep := Law.indep_pi_of_disjoint (fun _ : X => unif Y) (· ≠ x) (f := fun k => update k x 0) (g := fun k => k x)
    (fun k k' same => funext fun i => by by_cases e : i = x <;> simp [update, e, same]) fun k k' same => same x (by simp)
  refine .of_eq ?_
  rw [Law.Indep, Law.pi_map_apply, ← Law.iid, ← unif_fun] at indep
  exact indep

/-- The table with nothing erased. -/
def wholeTable (X Y : Type) : Puncturable (X → Y) (X → Y) X Y where
  eval k := k
  puncture k _ := k
  evalPunctured k := k
  correct _ _ _ _ := rfl

/-- The table with nothing erased is broken by one gate. -/
theorem wholeTable_not_secure [Finite X] [Nonempty X] (h : (wholeTable X F2).Secure 1 ε) : 1 / 2 ≤ ε := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := Indist.accept (h x) (D := fun p => p.1 x + p.2) (IsProj.op (· + ·) (by fun_prop) (by fun_prop)) 0
  rw [pr_law, Law.pr_eq_one _ fun k => by exact CharTwo.add_self_eq_zero (k x),
    show (law fun k => ((wholeTable X F2).puncture k x, (wholeTable X F2).eval k x)).map Prod.fst = unif _ from rfl,
    unif_prod_unif, pr_linear_eq_zero (φ := fun p : (X → F2) × F2 => p.1 x + p.2) (fun _ _ => by simp; ring)
      fun b => ⟨(0, b), by simp⟩] at this
  exact le_trans (by norm_num) this

end Cryptography.Sanity.PrimitiveFunctions
