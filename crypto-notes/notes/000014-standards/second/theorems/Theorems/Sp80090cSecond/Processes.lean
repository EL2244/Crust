import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor
import Standards.Sp80090a.Lemmas
import Standards.Sp80090cSecond

/-! # SP 800-90C, second text: what the processes do, and the processes in the words of their steps -/
namespace Standards.Sp80090cSecond
open Sp80090a (Flag Mechanism DRBG)
open Sp80090a.Flag Call Method
open Plan (ask)
variable {α β σ : Type}

/-! ## 2.8 Processes -/

@[simp] theorem pure_eq (a : α) : (pure a : Plan α) = .done a := rfl
@[simp] theorem bind_eq (p : Plan α) (f : α → Plan β) : p >>= f = p.bind f := rfl

theorem map_eq (f : α → β) (p : Plan α) : f <$> p = p.bind fun a => .done (f a) := rfl

theorem Plan.bind_done (p : Plan α) : p.bind done = p := by induction p <;> simp_all [bind]

theorem Plan.bind_bind {γ} (p : Plan α) (f : α → Plan β) (g : β → Plan γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by induction p <;> simp_all [bind]

instance : LawfulMonad Plan := .mk' _ Plan.bind_done (fun _ _ => rfl) Plan.bind_bind

/-- A process ends at the first status other than SUCCESS. -/
theorem run_bind (R : Device σ) (p : Plan α) (f : α → Plan β) (x : σ) : (p >>= f).run R x =
    match p.run R x with
    | (.ok a, x) => (f a).run R x
    | (.error status, x) => (.error status, x) := by
  induction p generalizing x with
  | call c next ih => simp only [bind_eq, Plan.bind, Plan.run] at *; rcases R c x with ⟨_ | _, _⟩ <;> simp [ih]
  | _ => rfl

theorem run_ask (R : Device σ) (c : Call) : (ask c).run R = R c := by
  funext x; simp only [ask, Plan.run]; rcases R c x with ⟨_ | _, _⟩ <;> rfl

/-- The same, at the type of each output. -/
theorem run_calls (R : Device σ) :
    (∀ i n s a, Plan.run (α := Vector Bool n) R (ask (DRBG_Generate i n s a)) = R (DRBG_Generate i n s a)) ∧
    (∀ i n a, Plan.run (α := Vector Bool n) R (ask (RBG3_Generate i n a)) = R (RBG3_Generate i n a)) ∧
    (∀ i a, Plan.run (α := Unit) R (ask (DRBG_Reseed i a)) = R (DRBG_Reseed i a)) ∧
    (∀ s p, Plan.run (α := Nat) R (ask (DRBG_Instantiate s p)) = R (DRBG_Instantiate s p)) ∧
    ∀ n m i, Plan.run (α := Bits) R (ask (Get_entropy_bitstring n m i)) = R (Get_entropy_bitstring n m i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> exact run_ask ..

theorem run_map (R : Device σ) (f : α → β) (p : Plan α) (x : σ) :
    (f <$> p).run R x = (p.run R x).map (·.map f) id := by
  rw [map_eq_pure_bind, run_bind]; rcases p.run R x with ⟨_ | _, _⟩ <;> rfl

/-- What every call preserves, the process preserves. -/
theorem run_invariant {γ} {R : Device σ} (f : σ → γ) (h : ∀ c x, f (R c x).2 = f x) (p : Plan α) (x : σ) :
    f (p.run R x).2 = f x := by
  induction p generalizing x with
  | call c next ih => have := h c x; simp only [Plan.run]; rcases e : R c x with ⟨_ | _, _⟩ <;> simp_all
  | _ => rfl

/-- The calls that a process makes on the way to the result `a`. -/
inductive Path : Plan α → List Call → α → Prop
  | done (a) : Path (.done a) [] a
  | call {c next T a} (output) : Path (next output) T a → Path (.call c next) (c :: T) a

/-- A device that records the calls. -/
def Device.logged (R : Device σ) : Device (σ × List Call) := fun c (x, T) => (R c x).map id (·, T ++ [c])

theorem Path.of_run {R : Device σ} {p : Plan α} {x x' T T' a} (e : p.run R.logged (x, T) = (.ok a, x', T')) :
    ∃ U, T' = T ++ U ∧ Path p U a := by
  induction p generalizing x T with
  | done => obtain ⟨rfl, -, rfl⟩ : _ = a ∧ _ = x' ∧ _ = T' := by simpa [Plan.run] using e
            exact ⟨[], by simp, .done _⟩
  | refuse => simp [Plan.run] at e
  | call c next ih =>
    simp only [Plan.run, Device.logged] at e
    rcases h : R c x with ⟨_ | o, _⟩ <;> simp only [h, Prod.map, id, reduceCtorEq, Prod.mk.injEq, false_and] at e
    obtain ⟨U, rfl, hU⟩ := ih o e
    exact ⟨c :: U, by simp, .call o hU⟩

theorem Path.bind {p : Plan α} {f : α → Plan β} {T b} (h : Path (p >>= f) T b) :
    ∃ U V a, T = U ++ V ∧ Path p U a ∧ Path (f a) V b := by
  induction p generalizing T with
  | done a => exact ⟨[], T, a, rfl, .done a, h⟩
  | refuse => cases h
  | call c next ih =>
    rcases h with _ | ⟨o, h⟩
    obtain ⟨U, V, a, rfl, hU, hV⟩ := ih o h
    exact ⟨c :: U, V, a, rfl, .call o hU, hV⟩

theorem Path.map {p : Plan α} {f : α → β} {T b} (h : Path (f <$> p) T b) : ∃ a, b = f a ∧ Path p T a := by
  obtain ⟨U, V, a, rfl, hU, ⟨⟩⟩ := Path.bind (f := fun a => .done (f a)) h
  exact ⟨a, rfl, by simpa using hU⟩

theorem Path.ask {c T a} (h : Path (ask c) T a) : T = [c] := by
  rcases h with _ | ⟨_, _ | _⟩; rfl

theorem ss_key_eq (n s : Nat) : ss_key n s = min n s ∧ ss_key n s = Sp80090a.Security_strength_of_output n s := by
  simp only [ss_key, Sp80090a.Security_strength_of_output]; split <;> omega

/-- An instantiation has one of the three strengths, the lowest that meets the request. -/
theorem strength_instantiated {d : Design} {k seed reseed s p i} {D D' : DRBG d.M k σ}
    (e : d.drbg seed reseed (DRBG_Instantiate s p) D = (.ok i, D')) :
    ∃ j state, D'.obtain i = some (j, state) ∧ D.obtain i = none ∧
      state.security_strength = if s > 192 then 256 else if s ≤ 128 then 128 else 192 := by
  simp only [Design.drbg] at e
  split at e; swap; · simp at e
  generalize h : Sp80090a.Instantiate_function seed D _ _ _ _ _ = r at e
  rcases r with ⟨_ | j, _⟩ <;> simp [Except.map] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨t, _, _, _, ⟨t1, t2, t3⟩, -, -, empty, -, rfl⟩ := Sp80090a.Instantiate_ok h
  refine ⟨j, _, Sp80090a.obtain_eq_some.2 ⟨rfl, by rw [Sp80090a.getElem_set, if_yes rfl]⟩,
    by simp [Sp80090a.obtain_val, empty], ?_⟩
  simp [Sp80090a.strengths] at *; grind

/-! ## 2.3, 2.6 and 3.1 Entropy -/

section
variable {m : Nat} {S : Fin m → EntropySource}

theorem entropy_append (method) (T U : List (Event S)) : entropy method (T ++ U) = entropy method T + entropy method U ∧
    concatenation (T ++ U) = concatenation T ++ concatenation U := by simp [entropy, concatenation]

/-- Item 7 of 2.6. -/
theorem one_source (method) (i : Fin m) (X : List (Vector Bool (S i).ES_len)) (h : method.counts (S i)) :
    let T : List (Event S) := X.map (⟨i, .output ·⟩)
    len(concatenation T) = X.length * (S i).ES_len ∧ entropy method T = X.length * (S i).ES_entropy := by
  simp [concatenation, entropy, Event.bits, Event.entropy, Function.comp_def, h]

theorem Method_1_le (h : ∀ i, 0 ≤ (S i).ES_entropy) (T : List (Event S)) : entropy Method_1 T ≤ entropy Method_2 T := by
  refine List.sum_le_sum ?_
  rintro ⟨i, _ | _ | _⟩ - <;> simp [Event.entropy, Method.counts]
  split <;> simp [h]

/-- Method 1 counts what Method 2 counts of the physical sources. -/
theorem Method_1_eq (T : List (Event S)) : entropy Method_1 T = entropy Method_2 (T.filter fun e => (S e.1).physical) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨i, r⟩ := e
    cases h : (S i).physical <;> cases r <;> simp_all [entropy, Event.entropy, Method.counts]

/-- Items 3, 4 and 5 of 3.1. -/
theorem outcome_ok {n method failed failed' X} {T : List (Event S)} (e : outcome n method failed T = (.ok X, failed')) :
    ∃ U, U.Sublist T ∧ X = concatenation U ∧ n ≤ entropy method U ∧
      (∀ e ∈ U, e.1 ∉ failed ∧ ⟨e.1, .failure⟩ ∉ T) ∧ ∃ i, method.counts (S i) ∧ i ∉ failed' := by
  simp only [outcome, Prod.mk.injEq] at e
  obtain ⟨e, rfl⟩ := e
  split at e; · simp at e
  split at e; swap; · simp at e
  refine ⟨_, List.filter_sublist, (Except.ok.inj e).symm, ‹_›, fun e he => ?_, by simp_all⟩
  simp only [List.mem_filter, List.mem_append, List.mem_map, decide_eq_true_eq, not_or, not_exists, not_and] at he
  exact ⟨he.2.1, fun h => he.2.2 _ ⟨h, rfl⟩ rfl⟩

/-- Every failure is reported, and the operation ends when all counted sources have failed. -/
theorem outcome_failed (n method failed) (T : List (Event S)) :
    (∀ i, i ∈ (outcome n method failed T).2 ↔ i ∈ failed ∨ ⟨i, .failure⟩ ∈ T) ∧
    ((outcome n method failed T).1 = .error CATASTROPHIC_ERROR_FLAG ↔
      ∀ i, method.counts (S i) → i ∈ (outcome n method failed T).2) := by
  refine ⟨fun i => ?_, by simp only [outcome]; split_ifs <;> simp_all⟩
  simp only [outcome, List.mem_append, List.mem_map, List.mem_filter]
  refine or_congr_right ⟨?_, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
  rintro ⟨⟨j, _ | _ | _⟩, ⟨h, f⟩, rfl⟩ <;> simp_all [Event.fails]

end

/-! ## 3.2 Conditioning -/

theorem Table2 : [HashName.SHA_256, .SHA_512_256, .SHA3_256, .SHA_384, .SHA3_384, .SHA_512, .SHA3_512].map
    (·.hash.outlen) = [256, 256, 256, 384, 384, 512, 512] := rfl

theorem ceilDiv_eq (n b : Nat) [NeZero b] : ceilDiv n b = ⌈(n / b : ℚ)⌉₊ := by
  have hb : (0 : ℚ) < b := by exact_mod_cast Nat.pos_of_neZero b
  refine le_antisymm (ceilDiv_le ?_) (Nat.ceil_le.2 ?_)
  · exact_mod_cast (div_le_iff₀ hb).1 (Nat.le_ceil (n / b : ℚ))
  · exact (div_le_iff₀ hb).2 (by exact_mod_cast le_ceilDiv_mul n b)

/-- Steps 1 and 2 of 3.2.2.1: the requests cover `n`, and each fits an output block. -/
theorem requests (n output_len : Nat) [NeZero output_len] [NeZero (ceilDiv n output_len)] :
    n ≤ ceilDiv n (ceilDiv n output_len) * ceilDiv n output_len ∧ ceilDiv n (ceilDiv n output_len) ≤ output_len :=
  ⟨le_ceilDiv_mul .., ceilDiv_le (Nat.mul_comm .. ▸ le_ceilDiv_mul ..)⟩

/-- The counters of the loops stay below `2^32` for such `n`. -/
theorem counter_lt (n b : Nat) [NeZero b] (h : n + b ≤ 2 ^ 32) : ceilDiv n b * b < 2 ^ 32 := by
  have := Nat.div_mul_le_self (n + (b - 1)) b
  have := Nat.pos_of_neZero b
  unfold ceilDiv; omega

theorem blocks_succ {b v : Nat} (block : Fin (v + 1) → Plan (Vector Bool b)) : Vector.toList <$> blocks _ block =
    block 0 >>= fun X => (X.toList ++ ·) <$> Vector.toList <$> blocks v fun i => block i.succ := by
  simp only [blocks, Vector.ofFnM_succ', bind_assoc, map_eq_pure_bind, pure_bind]
  congr; funext X; congr; funext Y; congr 1
  simp [← Vector.toList_toArray, Vector.flatten]

/-- "While `ctr < n`": pass `i` appends a block to `temp` and adds its length to the counter. -/
def While {b : Nat} [NeZero b] (n : Nat) (block : Nat → Plan (Vector Bool b)) (i ctr : Nat) (temp : Bits) : Plan Bits :=
  if ctr < n then do
    let X ← block i
    While n block (i + 1) (ctr + b) (temp ++ X)
  else return temp
termination_by n - ctr
decreasing_by have := NeZero.ne b; omega

theorem While_eq {b : Nat} [NeZero b] (n : Nat) (block : Nat → Plan (Vector Bool b)) (i ctr : Nat) (temp : Bits) :
    While n block i ctr temp = (temp ++ ·) <$> Vector.toList <$> blocks (ceilDiv (n - ctr) b) fun j => block (i + j) := by
  fun_induction While n block i ctr temp with
  | case1 i ctr temp h ih =>
    have e := Sp80090a.ceilDiv_succ (n := n - ctr) (b := b) (by omega)
    rw [Nat.sub_sub] at e
    simp only [ih]
    generalize ceilDiv (n - ctr) b = v at *
    subst e
    simp [blocks_succ, -bind_eq, Nat.add_assoc, Nat.add_comm 1]
  | case2 i ctr temp h =>
    have e : ceilDiv (n - ctr) b = 0 := Nat.le_zero.1 (ceilDiv_le (by omega))
    generalize ceilDiv (n - ctr) b = v at *
    subst e
    simp [blocks, -pure_eq]

/-- The steps of 3.2.2.2 and 6.5.1.2, and so of B.5.2.2 and B.6.2. -/
theorem fill_eq {b : Nat} [NeZero b] (n : Nat) (block : Nat → Plan (Vector Bool b)) :
    Vector.toList <$> fill n (fun i => block i) = (·.take n) <$> While n block 0 0 [] := by
  simp [While_eq, fill]

theorem Path.blocks {b v : Nat} {block : Fin v → Plan (Vector Bool b)} {calls : Fin v → List Call → Prop}
    (each : ∀ i T X, Path (block i) T X → calls i T) {T X} (h : Path (blocks v block) T X) :
    ∃ U : Fin v → List Call, T = (List.ofFn U).flatten ∧ ∀ i, calls i (U i) := by
  replace h := h.map
  obtain ⟨Y, -, h⟩ := h
  clear X
  induction v generalizing T with
  | zero => rw [Vector.ofFnM_zero] at h; cases h; exact ⟨Fin.elim0, rfl, (·.elim0)⟩
  | succ v ih =>
    rw [Vector.ofFnM_succ'] at h
    obtain ⟨T₁, _, _, rfl, h₁, h⟩ := h.bind
    obtain ⟨T₂, _, _, rfl, h₂, ⟨⟩⟩ := h.bind
    obtain ⟨U, rfl, hU⟩ := ih (calls := fun i => calls i.succ) (fun i => each i.succ) _ h₂
    exact ⟨Fin.cons T₁ U, by simp, Fin.cases (each _ _ _ h₁) hU⟩

theorem Path.conditioned {C method target w T X} (h : Path (conditioned C method target w) T X) :
    T = [Get_entropy_bitstring w method target] := by
  obtain ⟨_, _, a, rfl, h₁, h₂⟩ := h.bind
  cases e : C.apply a <;> rw [e] at h₂ <;> cases h₂
  simpa using h₁.ask

theorem conditioned_calls {C n method target T X} [NeZero (ceilDiv n C.output_len)]
    (h : Path (Get_conditioned_input C n method target) T X) : T = .replicate (ceilDiv n C.output_len)
      (Get_entropy_bitstring (ceilDiv n (ceilDiv n C.output_len)) method target) := by
  obtain ⟨U, rfl, hU⟩ := Path.blocks (fun _ _ _ h => h.conditioned) h
  obtain rfl : U = fun _ => [Get_entropy_bitstring (ceilDiv n (ceilDiv n C.output_len)) method target] := funext hU
  simp

/-- Each block of output has 64 bits more entropy behind it than it has bits. -/
theorem full_entropy_calls {C n method target T X} (h : Path (Get_conditioned_full_entropy_input C n method target) T X) :
    T = .replicate (ceilDiv n C.output_len) (Get_entropy_bitstring (C.output_len + 64) method target) := by
  obtain ⟨_, -, h⟩ := h.map
  obtain ⟨U, rfl, hU⟩ := Path.blocks (fun _ _ _ h => h.conditioned) h
  simp [funext hU]

/-! ## 4 RBG1 -/

section
variable {k : Nat} {d : Design} {source : RandomnessSource} {R : Device σ} {h : source.ForRBG1}

/-- Requirements 3, 4 and 5 of 4.3.1, 10 and 13 of 4.3.2. -/
theorem RBG1.refusals (D : DRBG d.M k σ) (DRBG1 i n s a) (y : Option Nat) :
    (RBG1 d source R h (DRBG_Generate i n s a) (uninstantiated D, y)).1 = .error ERROR_FLAG ∧
    RBG1 d source R h (DRBG_Reseed i a) (D, y) = (.error ERROR_FLAG, D, y) ∧
    RBG1 d source R h (DRBG_Instantiate s a) (D, some DRBG1) = (.error ERROR_FLAG, D, some DRBG1) ∧
    RBG1 d source R h (Instantiate_sub_DRBG s a) (D, none) = (.error ERROR_FLAG, D, none) := by
  refine ⟨?_, by cases y <;> rfl, rfl, rfl⟩
  have : (uninstantiated D).obtain i = none := by simp [uninstantiated, DRBG.obtain]
  cases y <;> simp [RBG1, generator, Sp80090a.Generate_function_without_reseed, Sp80090a.Generate_function.check, this]

theorem RBG1.generator_source (y c) (D : DRBG d.M k σ) : (generator d y c D).2.source = D.source := by
  cases c <;> simp only [generator, Sp80090a.Generate_function_without_reseed, Sp80090a.Uninstantiate_function]
  repeat' split
  all_goals simp_all [uninstantiated, DRBG.set]
  all_goals grind

theorem RBG1.generator_ok {y i n s a X} {D D' : DRBG d.M k σ}
    (e : generator d y (DRBG_Generate i n s a) D = (.ok X, D')) :
    ∃ (j : Fin k), ∃ state state', D.internal_state[j] = some state ∧ D' = D.set j (some state') := by
  simp only [generator, Sp80090a.Generate_function_without_reseed] at e
  split at e; swap; · simp at e
  generalize hc : Sp80090a.Generate_function.check D i n s false a _ = r at e
  rcases r with _ | ⟨j, state, a⟩; · simp at e
  rcases hG : d.M.Generate_algorithm state.working_state n a with _ | ⟨_, W⟩ <;> simp [hG] at e
  exact ⟨j, _, _, (Sp80090a.obtain_eq_some.1 (Sp80090a.check_eq_some.1 hc).1).2, e.2.symm⟩

private theorem find_map {n} (v : Vector (Option α) n) :
    (v.map (·.isNone)).findFinIdx? id = v.findFinIdx? (·.isNone) := by
  obtain ⟨a, rfl⟩ := v
  refine Option.map_injective (f := Fin.val) (fun _ _ => Fin.ext) ?_
  simp [Vector.findFinIdx?, Function.comp_def, ← Array.findIdx?_eq_map_findFinIdx?_val]

/-- The steps of 4.2.1, where DRBG1 has a strength that the design supports. -/
theorem RBG1.Instantiate_sub_eq (DRBG1 s p) (D : DRBG d.M k σ) (hp : d.M.unit ∣ len(p))
    (supported : ∀ x ∈ D.obtain DRBG1, 128 ≤ x.2.security_strength ∧
      x.2.security_strength ≤ d.M.highest_supported_security_strength)
    {t} (step4 : t = if s > 192 then 256 else if s ≤ 128 then 128 else 192) :
    Instantiate_sub d DRBG1 s p D =
      match D.obtain DRBG1 with
      | none => (.error ERROR_FLAG, D)
      | some (_, state) =>
        if s > state.security_strength then (.error ERROR_FLAG, D)
        else if h3 : len(p) > d.M.max_personalization_string_length then (.error ERROR_FLAG, D) else
        match generator d (some DRBG1) (DRBG_Generate DRBG1 (d.amount .instantiate t) t []) D with
        | (.error status, D) => (.error status, D)
        | (.ok seed_material, D) =>
          if h : d.M.unit ∣ len(seed_material) ∧ d.M.min_length t ≤ len(seed_material) ∧
              len(seed_material) ≤ d.M.max_length then
            let W := d.M.Instantiate_algorithm t ⟨seed_material, h⟩ ⟨[], by simp⟩ ⟨p, hp, by omega, by omega⟩
            match D.internal_state.findFinIdx? (·.isNone) with
            | none => (.error ERROR_FLAG, D)
            | some i => (.ok i, D.set i (some ⟨W, t, false⟩))
          else (.error ERROR_FLAG, D) := by
  unfold Instantiate_sub
  rcases e : D.obtain DRBG1 with _ | ⟨j, state⟩; · rfl
  have := supported _ e
  by_cases h2 : s > state.security_strength; · simp [h2]
  simp only [Option.any_some, Nat.not_lt.1 h2, decide_true, ite_true, h2, ite_false, Design.drbg, hp, dite_true,
    Sp80090a.Instantiate_eq, show ¬max s 128 > d.M.highest_supported_security_strength by simp at this; omega]
  by_cases h3 : len(p) > d.M.max_personalization_string_length; · simp [h3, Except.map]
  rw [show (if max s 128 ≤ 112 then 112 else if max s 128 ≤ 128 then 128 else if max s 128 ≤ 192 then 192 else 256) = t
    by subst step4; split_ifs <;> omega]
  simp only [h3, dite_false, Bool.false_eq_true, false_and, ite_false, Sp80090a.seeded, Design.source,
    RandomnessSource.seeding, ask, map_eq, bind_eq, Plan.bind, Plan.run]
  generalize hg : generator d (some DRBG1) (DRBG_Generate DRBG1 (d.amount .instantiate t) t []) D = r
  rcases r with ⟨_ | X, D'⟩; · rfl
  have empty : D'.internal_state.findFinIdx? (·.isNone) = D.internal_state.findFinIdx? (·.isNone) := by
    obtain ⟨i, _, _, hi, rfl⟩ := generator_ok hg
    rw [← find_map, ← find_map D.internal_state]
    congr 1; ext l hl; simp only [DRBG.set, Vector.getElem_map, Vector.getElem_set]; split <;> simp_all
  simp only [Prod.map, Except.map, id, empty]
  split_ifs; swap; · rfl
  simp only [pure_eq, Plan.run]
  generalize D.internal_state.findFinIdx? _ = r
  rcases r with _ | i; · rfl
  simp only [DRBG.set, Prod.mk.injEq, true_and, DRBG.mk.injEq, and_true]
  ext1 l hl
  simp only [Vector.getElem_set, Vector.getElem_ofFn, Fin.getElem_fin, eq_comm (a := l)]
  split <;> rfl

/-- After its instantiation the construction does not use the randomness source. -/
theorem RBG1.source_unused (c) (D : DRBG d.M k σ) (DRBG1) :
    (RBG1 d source R h c (D, some DRBG1)).2.1.source = D.source ∧
    (RBG1 d source R h c (D, some DRBG1)).2.2 = some DRBG1 := by
  cases c <;> refine ⟨?_, rfl⟩ <;> simp only [RBG1, Prod.map, generator_source]
  simp only [Instantiate_sub]
  split; swap; · rfl
  rename_i s p _
  have (seed) (h : ∀ a b c p x, (seed a b c p x).2.source = x.source) :
      (d.drbg (k := k) seed seed (DRBG_Instantiate s p) ⟨D.internal_state, D⟩).2.source.source = D.source := by
    simp only [Design.drbg, Sp80090a.Instantiate_eq, Sp80090a.seeded]
    grind [DRBG.set]
  have := this (d.source .instantiate (RandomnessSource.DRBG DRBG1 []).seeding (generator d (some DRBG1)))
    fun _ _ _ _ => run_invariant DRBG.source (generator_source _) _
  split <;> simp_all

end

/-! ## 5 RBG2 -/

/-- The DRBG generates only below the limit, whatever the length of the request, and counts what it generates. -/
theorem limited_generate (d : Design) (W c n a) :
    d.limited.M.Generate_algorithm (W, c) n a =
      if 2 ^ 17 ≤ c then none else (d.M.Generate_algorithm W n a).map fun (X, W) => (X, W, c + n) := by
  simp only [Design.limited, ← Nat.not_lt, ite_not]; rfl

/-- Without additional input, the reseed within DRBG_Generate is a reseed before it. -/
theorem reseed_first {M : Mechanism} {k} (reseed : Sp80090a.Source M.unit σ) (D : DRBG M k σ) {i n s j state Null}
    (ok : Sp80090a.Generate_function.check D i n s false [] (by simp) = some (j, state, Null)) :
    Sp80090a.reseedThenDeliver reseed D j n false Null =
      match Sp80090a.Reseed_function reseed D i false [] (by simp) with
      | (.ok (), D) => Sp80090a.Generate_function reseed D i n s false [] (by simp)
      | (.error status, D) => (.error status, D) := by
  obtain ⟨e, hn, hs, -, hN⟩ := Sp80090a.check_eq_some.1 ok
  obtain ⟨rfl, -⟩ := Sp80090a.obtain_eq_some.1 e
  obtain ⟨_, _⟩ := Null
  obtain rfl : _ = [] := hN
  rw [Sp80090a.reseedThenDeliver_eq]
  generalize hr : Sp80090a.Reseed_function reseed D j false _ _ = r
  rcases r with ⟨_ | _, D'⟩; · rfl
  obtain ⟨j', s', _, x, _, e', -, -, rfl⟩ := Sp80090a.Reseed_ok.1 hr
  obtain ⟨rfl, rfl⟩ : j = j' ∧ state = s' := by simpa [e] using e'
  obtain ⟨_, fresh⟩ := Option.ne_none_iff_exists'.1 (M.fresh _ state.working_state x ⟨[], by simp⟩ n ⟨[], by simp⟩)
  simp [Sp80090a.Generate_eq, Sp80090a.Generate_function.check, Sp80090a.obtain_val, DRBG.set,
    Sp80090a.deliver, Nat.not_lt.2 hn, Nat.not_lt.2 hs, fresh]

/-! ## 6 RBG3 -/

/-- The fresh entropy that step 3.1 of 6.5.1.2 obtains. -/
def ReseedMethod.fresh (method : ReseedMethod) (d : Design) (s : Nat) : Nat :=
  d.amount method.purpose s + if method = .B then 64 else 0

theorem Table4 (c P h c' P' h' c'' P'' h'') (M) (method : ReseedMethod) :
    [(Design.CTR_DRBG Sp80090a.AES_128 c P h, 0), (.CTR_DRBG Sp80090a.AES_192 c' P' h', 1),
      (.CTR_DRBG Sp80090a.AES_256 c'' P'' h'', 2)].map (fun (d, E) =>
        let s := (Primitive.AES E).highest
        (s, d.amount .reseed s, ReseedMethod.A.fresh d s, s + 64)) =
      [(128, 256, 256, 192), (192, 320, 320, 256), (256, 384, 384, 320)] ∧
    [128, 192, 256].map (fun s => (s, (Design.other M).amount .reseed s, method.fresh (.other M) s)) =
      [(128, 128, 192), (192, 192, 256), (256, 256, 320)] := by
  cases method <;> exact ⟨rfl, rfl⟩

theorem xor_calls {C s i n a T X} (h : Path (RBG3_XOR.generate C s i n a) T X) :
    ∃ U Y, Path (fullEntropyBits C n Method_1) U Y ∧ T = U ++ [DRBG_Generate i n s a] := by
  simp only [RBG3_XOR.generate, seq_eq_bind_map, bind_map_left] at h
  obtain ⟨U, _, Y, rfl, hU, h⟩ := h.bind
  obtain ⟨_, -, h⟩ := h.map
  exact ⟨U, Y, hU, h.ask ▸ rfl⟩

/-- The calls in one pass through step 3 of 6.5.1.2. -/
def Pass (s i : Nat) (a : Bits) (U : List Call) : ReseedMethod → Prop
  | .A => U = [DRBG_Reseed i a, DRBG_Generate i s s a]
  | .B => ∃ extra_bits, U = [Get_entropy_bitstring 64 Method_1 none, DRBG_Reseed i (extra_bits ++ a), DRBG_Generate i s s a]

/-- Figures 25 and 26: a reseed before each `s` bits, and the additional input in the first pass only. -/
theorem rs_calls {method s i n a T X} [NeZero s] (h : Path (RBG3_RS.generate method s i n a) T X) :
    ∃ U : Fin (ceilDiv n s) → List Call, T = (List.ofFn U).flatten ∧
      ∀ j, Pass s i (if j.val = 0 then a else []) (U j) method := by
  obtain ⟨_, -, h⟩ := h.map
  refine Path.blocks (calls := fun j U => Pass s i (if j.val = 0 then a else []) U method) (fun j T X h => ?_) h
  simp only [seqRight_eq_bind] at h
  obtain ⟨_, _, _, rfl, h₁, h₂⟩ := h.bind
  cases method
  · rw [h₁.ask, h₂.ask]; rfl
  · obtain ⟨_, _, x, rfl, h₀, h₁⟩ := h₁.bind
    exact ⟨x, by rw [h₀.ask, h₁.ask, h₂.ask]; rfl⟩

/-- Figure 27: a direct request that succeeds begins with step 3.1 just if `last_call` is set. -/
theorem direct_calls {method last_call i n s a T X} (h : Path (RBG3_RS.direct method last_call i n s a) T X) :
    ∃ U, T = U ++ [DRBG_Generate i n s a] ∧ match last_call, method with
      | false, _ => U = []
      | true, .A => U = [DRBG_Reseed i a]
      | true, .B => ∃ extra_bits, U = [Get_entropy_bitstring 64 Method_1 none, DRBG_Reseed i (extra_bits ++ a)] := by
  simp only [RBG3_RS.direct, seqRight_eq_bind] at h
  obtain ⟨U, _, _, rfl, h₁, h₂⟩ := h.bind
  refine ⟨U, by rw [h₂.ask], ?_⟩
  cases last_call
  · cases h₁; rfl
  cases method
  · exact h₁.ask
  · obtain ⟨_, _, x, rfl, h₀, h₁⟩ := h₁.bind
    exact ⟨x, by rw [h₀.ask, h₁.ask]; rfl⟩

/-- A request to the construction is noted, a direct request follows the note, and its success clears it. -/
theorem rs_last {k d method seed reseed h i n s a X} {R : Device σ} {y y' : DRBG _ k σ × List Nat} :
    i ∈ (RBG3_RS d method seed reseed R h (RBG3_Generate i n a) y).2.2 ∧
    (RBG3_RS d method seed reseed R h (DRBG_Generate i n s a) y).map id (·.1) =
      (RBG3_RS.direct method (i ∈ y.2) i n s a).run
        (components (RBG2 d Method_1 seed reseed R method.purpose ⟨h.1, .inl h.2.1⟩) R) y.1 ∧
    (RBG3_RS d method seed reseed R h (DRBG_Generate i n s a) y = (.ok X, y') → i ∉ y'.2) := by
  refine ⟨List.mem_cons_self, rfl, fun e => ?_⟩
  simp only [RBG3_RS, noting, Prod.mk.injEq] at e
  simp [← e.2, e.1, Except.toOption]

/-- B.6.3 and 6.5.1.3 differ only on requests that the checks refuse. -/
theorem B6.direct {k} (d : Design) (seed reseed) (D : DRBG d.M k σ) (last_call i n)
    (ok : (Sp80090a.Generate_function.check D i n 256 false [] (by simp)).isSome) :
    B6.DRBG_Generate reseed D last_call i n =
      noting ((RBG3_RS.direct .A last_call i n 256 []).run (d.drbg seed reseed) D) last_call fun _ => false := by
  obtain ⟨⟨j, state, Null⟩, ok⟩ := Option.isSome_iff_exists.1 ok
  simp only [B6.DRBG_Generate, ok, RBG3_RS.direct, seqRight_eq_bind, run_bind, run_calls]
  congr 1
  cases last_call
  · simp [Plan.run, Design.drbg, Sp80090a.Generate_function, ok]
  · rw [Sp80090a.from7_reseed (.inl rfl), reseed_first _ _ ok]
    simp only [ite_true, ReseedMethod.reseed, run_calls, Design.drbg, List.length_nil, Nat.dvd_zero, dite_true]
    rcases Sp80090a.Reseed_function reseed D i false [] _ with ⟨_ | _, _⟩ <;> rfl

/-! ## 7 RBGC -/

namespace Tree
variable {n : Nat} (t : Tree n)

theorem lt_of_mem_ancestors {i j} (h : j ∈ t.ancestors i) : j < i ∧ i < n := by
  induction t generalizing i with
  | root => simp [ancestors] at h
  | child t d p ih =>
    simp only [ancestors] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ih h; omega
    · have := ih h; omega

/-- The ancestors of an ancestor follow it in the list. -/
theorem ancestors_suffix {i j} (h : j ∈ t.ancestors i) : j :: t.ancestors j <:+ t.ancestors i := by
  induction t generalizing i with
  | root => simp [ancestors] at h
  | @child n t d p ih =>
    have lt := lt_of_mem_ancestors _ h
    simp only [ancestors, show j ≠ n by omega, ite_false] at h ⊢
    split at h <;> simp only [*, ite_true, ite_false]
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact (ih h).trans (List.suffix_cons ..)

theorem ancestors_cons {i p rest} (h : t.ancestors i = p :: rest) : rest = t.ancestors p := by
  induction t generalizing i with
  | root => simp [ancestors] at h
  | @child n t d q ih =>
    have lt := lt_of_mem_ancestors _ (h ▸ List.mem_cons_self)
    simp only [ancestors, show p ≠ n by omega, ite_false] at h ⊢
    split at h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
    · exact ih h

/-- A source for reseeding is nearer to the root. -/
theorem MayReseed.depth_lt {t : Tree n} {i j} (h : t.MayReseed i j) :
    (t.ancestors j).length < (t.ancestors i).length := by
  rcases h with h | ⟨g, hi, hj⟩
  · exact (t.ancestors_suffix h).length_le
  · rcases ei : t.ancestors i with _ | ⟨p, _ | ⟨g', rest⟩⟩ <;> simp [ei] at hi
    rcases ej : t.ancestors j with _ | ⟨g', rest'⟩ <;> simp [ej] at hj
    subst hi hj
    simp [t.ancestors_cons ej, t.ancestors_cons (t.ancestors_cons ei).symm]

/-- There are no seed loops. -/
theorem no_loop (i : Nat) : ¬Relation.TransGen t.MayReseed i i := by
  suffices ∀ {i j}, Relation.TransGen t.MayReseed i j → (t.ancestors j).length < (t.ancestors i).length from
    fun h => Nat.lt_irrefl _ (this h)
  intro i j h
  induction h with
  | single h => exact h.depth_lt
  | tail _ h ih => exact h.depth_lt.trans ih

/-- A request to a construction leaves the internal states of later constructions as they are. -/
theorem construction_later {initial R reseeder input h d parent i} (hi : i ≠ n) (c)
    (D : (t.child d parent).State σ) :
    ((t.child d parent).construction initial R reseeder input h i c D).2.internal_state = D.internal_state := by
  simp [construction, hi, Device.behind, Device.inside]

/-- Figure 30, with `DRBG_i` as number `i - 1`. DRBG3 may not reseed DRBG2, as in Figure 39. -/
theorem figure30 (d : Design) :
    let t := (((root d).child d 0).child d 1).child d 0
    (List.range 4).map (fun i => (List.range 4).filter (t.MayReseed i ·)) = [[], [0], [0, 1, 3], [0]] := rfl

theorem figure45 (d : Design) :
    let t := (((((((root d).child d 0).child d 1).child d 0).child d 0).child d 4).child d 5).child d 5
    (List.range 8).filter (t.MayReseed 5 ·) = [0, 1, 3, 4] := rfl

end Tree

/-! ## 8 Testing -/

theorem terminated (R : Device σ) (c x) : R.terminating c (failureDetected x) =
      (.error CATASTROPHIC_ERROR_FLAG, failureDetected x) ∧
    ((R.terminating c (resumed x)).1 = (R c x.1).1) ∧
    ((R.terminating c x).1 = .error CATASTROPHIC_ERROR_FLAG ↔ (R.terminating c x).2.2) := by
  obtain ⟨x, _ | _⟩ := x <;> simp [Device.terminating, failureDetected, resumed]
  rcases R c x with ⟨⟨_ | _⟩ | _, _⟩ <;> simp

/-! ## B Examples -/

/-- The requests to the randomness sources in B.2.1, B.3.1, B.4, B.5, B.6 and B.7, for `M` among HMAC_DRBG, Hash_DRBG
and CTR_DRBG with a derivation function. -/
theorem examples (M : Mechanism) (c P h i) :
    let d := Design.other M
    let root := Design.CTR_DRBG Sp80090a.AES_192 c P h
    let asks (d : Design) (source : RandomnessSource) purpose s := source.seeding (d.amount purpose s) s
    asks d (.reseededDRBG i [] []) .instantiate 256 =
      (.call (DRBG_Reseed i []) fun _ => .call (DRBG_Generate i 384 256 []) (.done ·.toList)) ∧
    asks d (.DRBG i []) .instantiate 128 = .call (DRBG_Generate i 192 128 []) (.done ·.toList) ∧
    asks d (.DRBG i []) .instantiate 256 = .call (DRBG_Generate i 384 256 []) (.done ·.toList) ∧
    asks d (.DRBG i []) .reseed 128 = .call (DRBG_Generate i 128 128 []) (.done ·.toList) ∧
    asks d (.direct Method_1) .instantiate 256 = ask (Get_entropy_bitstring 384 Method_1 none) ∧
    asks d (.direct Method_1) .reseed 256 = ask (Get_entropy_bitstring 256 Method_1 none) ∧
    asks d (.direct Method_1) .reseedForFullEntropy 256 = ask (Get_entropy_bitstring 320 Method_1 none) ∧
    asks root (.direct Method_1) .instantiate 192 = ask (Get_entropy_bitstring 320 Method_1 none) ∧
    asks root (.direct Method_1) .reseed 192 = ask (Get_entropy_bitstring 320 Method_1 none) ∧
    (Conditioning.Hash Sp80090a.SHA256).output_len + 64 = 320 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Standards.Sp80090cSecond
