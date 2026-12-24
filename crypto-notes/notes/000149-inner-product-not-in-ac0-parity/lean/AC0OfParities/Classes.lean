import AC0OfParities.ExplicitBounds
import AC0OfParities.Asymptotics
import Shared.Complexity.Boolean.Classes
import Shared.LinearAlgebra.Subspaces
import Shared.LinearAlgebra.GrowthTactic

/-!
# AC⁰ ⊊ AC⁰ ∘ ⊕ ⊊ AC⁰[2]

The size of a circuit does not count its parities, and a gate may read exponentially many. But an AND of parities is a system of
affine equations, which follows from `n + 1` of its members. So a circuit of polynomial size needs only polynomially many
parities, and each of these is one gate of AC⁰[2]. Parity separates the first two classes, and inner product the last two.
-/

namespace AC0OfParities

open Complexity Filter Finset

variable {V : Type} [Fintype V] {f : (V → ZMod 2) → ZMod 2} {s h : ℕ}

/-! ## A circuit needs few parities -/

/-- A system of affine equations in `n` variables follows from `n + 1` of them, those in a basis of its span. -/
theorem exists_few_equations {κ : Type} [Finite κ] (p : κ → parities V) (value : κ → ZMod 2) :
    ∃ T : Finset κ, #T ≤ Fintype.card V + 1 ∧ ∀ z, (∀ k ∈ T, (p k).1 z = value k) → ∀ k, (p k).1 z = value k := by
  choose a b eq using fun k => hasDegreeLEIn_one_iff.1 (p k).2
  let row (k : κ) : Option V → ZMod 2 := fun i => i.elim (b k - value k) (a k)
  obtain ⟨T, -, -, spans, card⟩ :=
    exists_finset_extension_span_eq (K := ZMod 2) row (s := ∅) linearIndependent_empty_type
  refine ⟨T, card.trans_le ((Submodule.finrank_le _).trans (by simp)), fun z holds k => ?_⟩
  let satisfied := LinearMap.ker (Fintype.linearCombination (ZMod 2) fun i : Option V => i.elim 1 z)
  have mem_iff (k) : row k ∈ satisfied ↔ (p k).1 z = value k := by
    simp [satisfied, Fintype.linearCombination_apply, row, eq, sub_add_eq_add_sub, sub_eq_zero, add_comm (b k)]
  exact (mem_iff k).1 <| (Submodule.span_le.2 (Set.range_subset_iff.2 fun k : T => (mem_iff k).2 (holds k k.2)))
    (spans ▸ Submodule.subset_span ⟨k, rfl⟩)

/-- An AND or OR gate needs only `n + 1` of the parities that it reads. The others may be replaced by constants. -/
theorem exists_few_parities_for_gate {g : Gate} (hg : GateSet.andOr g) (arg : Fin g.arity → Source (parities V) s) :
    ∃ (T : Finset (parities V)) (neutral : Fin g.arity → Bool), #T ≤ Fintype.card V + 1 ∧
      ∀ (z : V → ZMod 2) (v : Fin s → Bool) (x : Fin g.arity → Bool),
        (∀ a, x a = (arg a).value (fun p => toBool (p.1 z)) v ∨ x a = neutral a ∧ ∃ p ∉ T, arg a = .input p) →
        g.fn x = g.fn fun a => (arg a).value (fun p => toBool (p.1 z)) v := by
  classical
  obtain ⟨neutral, t, eq⟩ := GateSet.andOr_iff.1 hg
  choose p hp using fun a : {a // ∃ p, arg a = .input p} => a.2
  obtain ⟨T, card, implies⟩ := exists_few_equations p fun a => ofBool (neutral a)
  refine ⟨T.image p, neutral, card_image_le.trans card, fun z v x hx => ?_⟩
  rw [eq, eq]
  refine congrArg _ (decide_eq_decide.2 ⟨fun all a => ?_, fun all a => (hx a).elim (·.trans (all a)) (·.1)⟩)
  obtain same | ⟨-, q, -, hq⟩ := hx a
  · exact same.symm.trans (all a)
  have kept : ∀ b ∈ T, (p b).1 z = ofBool (neutral b) := fun b hb => by
    obtain same | ⟨-, q, dropped, hq⟩ := hx b
    · simp [← all, same, hp b]
    · exact absurd (mem_image.2 ⟨b, hb, Source.input.inj ((hp b).symm.trans hq)⟩) dropped
  simp [hp ⟨a, q, hq⟩, implies z kept ⟨a, q, hq⟩]

/-- A circuit of size `s` needs only `s (n + 1) + 1` parities. So the class is the same whether or not they are counted. -/
theorem HasCircuit.exists_few_parities (hf : HasCircuit (parities V) f s h) :
    ∃ T : Finset (parities V), #T ≤ s * (Fintype.card V + 1) + 1 ∧
      ∃ C : (T → Bool) → Bool, InSizeDepth .andOr C s h ∧ ∀ z, C (fun p => toBool (p.1.1 z)) = toBool (f z) := by
  classical
  obtain ⟨_, ⟨C, gates, size, ⟨level, below⟩, eval⟩, computes⟩ := hf
  have output (z) : C.wire (fun p => toBool (p.1 z)) (C.out ()) = toBool (f z) := by rw [← C.eval_eq, eval, ← computes]
  by_cases direct : ∃ p, C.out () = .input p
  · obtain ⟨p, hp⟩ := direct
    exact ⟨{p}, by simp, _, .input ⟨p, mem_singleton_self p⟩, by simpa [hp] using output⟩
  choose needed neutral card same using fun j => exists_few_parities_for_gate (gates j) (C.arg j)
  let T := univ.biUnion needed
  -- A wire from a parity outside `T` is replaced by the constant `b`.
  let prune (b : Bool) : Source (parities V) C.size → Source T C.size
    | .input p => if mem : p ∈ T then .input ⟨p, mem⟩ else .const b
    | .const c => .const c
    | .gate j => .gate j
  have gate {b w j} (e : prune b w = .gate j) : w = .gate j := by cases w <;> grind
  have value (b w) (x : parities V → Bool) (v) :
      (prune b w).value (x ·.1) v = w.value x v ∨ (prune b w).value (x ·.1) v = b ∧ ∃ p ∉ T, w = .input p := by
    rcases w with p | _ | _
    · by_cases mem : p ∈ T
      exacts [.inl (by simp [prune, mem]), .inr ⟨by simp [prune, mem], p, mem, rfl⟩]
    all_goals exact .inl rfl
  let C' : Circuit T Unit := ⟨C.size, C.gate, fun j a => prune (neutral j a) (C.arg j a), fun _ => prune false (C.out ()),
    fun j a i e => C.acyclic j a i (gate e)⟩
  refine ⟨T, ?_, (C'.eval · ()), ⟨C', gates, size, ⟨level, fun j a i e => below j a i (gate e)⟩, rfl⟩, fun z => ?_⟩
  · refine (card_biUnion_le.trans (sum_le_sum fun j _ => card j)).trans (Nat.le_succ_of_le ?_)
    simpa using size
  have values : C'.value (fun p => toBool (p.1.1 z)) = C.value fun p => toBool (p.1 z) :=
    C'.value_unique _ fun j => (C.value_eq _ j).trans <| .symm <| same j z _ _ fun a =>
      (value _ _ (fun p => toBool (p.1 z)) _).imp_right fun ⟨e, p, dropped, hp⟩ =>
        ⟨e, p, fun mem => dropped (mem_biUnion.2 ⟨j, mem_univ j, mem⟩), hp⟩
  refine (C'.eval_eq _ _).trans ?_
  rw [Circuit.wire, values, ← output]
  exact (value _ _ (fun p => toBool (p.1 z)) _).resolve_right fun ⟨_, p, _, hp⟩ => direct ⟨p, hp⟩

/-! ## The inclusions -/

/-- A parity is one gate of AC⁰[2]. -/
theorem inSizeDepth_of_mem_parities (hf : f ∈ parities V) :
    InSizeDepth (.andOrMod 2) (fun x => toBool (f fun i => ofBool (x i))) 1 1 := by
  obtain ⟨a, b, eq⟩ := hasDegreeLEIn_one_iff.1 hf
  refine ((inSizeDepth_sum_add b).subst fun i => if a i = 1 then .inl i else .inr false).congr fun x => ?_
  rw [eq]
  congr 2
  exact sum_congr rfl fun i _ => by obtain e | e := bit_cases (a i) <;> simp [e, ofBool]

theorem AC0Parity_subset_AC0Mod_two : AC0Parity ⊆ AC0Mod 2 := by
  rintro L ⟨k, h, circuits⟩
  refine ⟨k + 2, 1 + h, ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, n ^ k * (n + 1) + 1 + n ^ k ≤ n ^ (k + 2) := by growth
  filter_upwards [circuits, large] with n circuit large
  obtain ⟨T, card, C, top, computes⟩ := circuit.exists_few_parities
  have bottom := MapInSizeDepth.pi fun p : T => inSizeDepth_of_mem_parities p.1.2
  refine (((top.mono_gates fun _ => GateSet.andOr.andOrMod).comp bottom).mono ?_ le_rfl).congr fun x => by simp [computes]
  simp only [Fintype.card_coe, Fintype.card_fin] at card ⊢
  omega

/-- The parities do help: the class contains AC⁰, and also the parity of all the bits, which is not in AC⁰. -/
theorem AC0_ssubset_AC0Parity : AC0 ⊂ AC0Parity := by
  refine ⟨fun L ⟨k, h, circuits⟩ => ⟨k, h, circuits.mono fun n circuit => ?_⟩,
    fun sub => PARITY_notMem_AC0 (sub ⟨0, 0, .of_forall fun n => .input ?_⟩)⟩
  · exact ⟨_, circuit.rename fun i => ⟨_, hasDegreeLE_apply i⟩, by simp⟩
  refine (HasDegreeLEIn.sum (I := univ) fun i _ => hasDegreeLE_apply i).congr fun z => ?_
  have count : ∑ i, z i = #{i | toBool (z i) = true} := by simpa [toBool] using F2.sum_eq_card univ z
  rw [atLength_PARITY, parityOf, count]
  generalize #{i | toBool (z i) = true} = t
  rw [← ZMod.natCast_mod]
  obtain e | e := Nat.mod_two_eq_zero_or_one t <;> simp [Nat.odd_iff, e, ofBool]

/-! ## The language of inner product -/

theorem atLength_innerProduct {m : ℕ} (x : Fin (m + m) → Bool) :
    atLength innerProductLanguage (m + m) x = toBool (∑ i, ofBool (x (.castAdd m i)) * ofBool (x (.natAdd m i))) := by
  have halves : List.ofFn x = List.ofFn (fun i => x (.castAdd m i)) ++ List.ofFn fun i => x (.natAdd m i) := List.ofFn_add
  refine decide_eq_decide.2 ⟨fun ⟨m', a, b, e, one⟩ => ?_, fun one => ⟨m, _, _, halves, one⟩⟩
  obtain rfl : m = m' := by have := congrArg List.length e; simp at this; omega
  obtain ⟨ea, eb⟩ := List.append_inj (halves.symm.trans e) (by simp)
  rwa [← List.ofFn_injective ea, ← List.ofFn_injective eb] at one

/-- Inner product is a layer of AND gates with one parity gate on top. -/
theorem innerProduct_mem_AC0Mod_two : innerProductLanguage ∈ AC0Mod 2 := by
  refine ⟨1, 2, (eventually_ge_atTop 1).mono fun n pos => ?_⟩
  by_cases even : ∃ m, n = m + m
  · obtain ⟨m, rfl⟩ := even
    have ands (i : Fin m) : InSizeDepth (.andOrMod 2) (fun x => x (Fin.castAdd m i) && x (Fin.natAdd m i)) 1 1 :=
      (((inSizeDepth_forall (fun _ => true) false).mono_gates fun _ => GateSet.andOr.andOrMod).rename
        (cond · (Fin.natAdd m i) (Fin.castAdd m i))).congr fun x => by simp
    refine (((inSizeDepth_sum_add 0).comp (.pi ands)).mono (by simp; omega) le_rfl).congr fun x => ?_
    have table : ∀ a b, ofBool (a && b) = ofBool a * ofBool b := by decide
    simp only [atLength_innerProduct, table, add_zero]
  · exact (InSizeDepth.const false).congr fun x =>
      @decide_eq_false _ (_) fun ⟨m, a, b, e, _⟩ => even ⟨m, by simpa using congrArg List.length e⟩

/-- A circuit for the language at length `2m` is a circuit for `IP m`. -/
theorem hasCircuit_IP_of_language {m : ℕ}
    (circuit : HasCircuit (parities _) (fun z => ofBool (atLength innerProductLanguage (m + m) fun i => toBool (z i))) s h) :
    HasCircuit (parities _) (IP m) s h := by
  have renamed := circuit.comp (B := parities _) (· ∘ finSumFinEquiv.symm) fun a ha => rename_mem_parities ha _
  simp only [atLength_innerProduct, ofBool_toBool, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd] at renamed
  exact renamed

/-- **Theorem 1.2(a).** -/
theorem inner_product_not_in_AC0Parity : InnerProductNotInAC0Parity := by
  rintro ⟨k, h, circuits⟩
  have double : Tendsto (fun m : ℕ => m + m) atTop atTop := by growth
  have large : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ (m : ℝ) ^ (1 : ℝ) ≤ 2 * m ∧ (m + m) ^ k ≤ m ^ (k + 1) := by growth
  obtain ⟨m, circuit, ⟨pos, le, size⟩, none⟩ :=
    ((double.eventually circuits).and (large.and (eventually_not_hasCircuit h (k + 1) one_pos))).exists
  exact none (hard_for_parities m pos) le ((hasCircuit_IP_of_language circuit).mono size le_rfl)

theorem proper_subclass : ProperSubclass :=
  ⟨AC0Parity_subset_AC0Mod_two, fun sub => inner_product_not_in_AC0Parity (sub innerProduct_mem_AC0Mod_two)⟩

end AC0OfParities
