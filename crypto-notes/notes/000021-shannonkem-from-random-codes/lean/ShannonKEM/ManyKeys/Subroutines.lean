import ShannonKEM.Definitions.ManyKeys
import ShannonKEM.GeneralForm.Corruptions
/-!
# Building an attacker with corruptions, step by step

An attacker of the general form is built from its last step backwards. Everything is a function of
the situation `ω` in which she runs, and `K` is the set of such functions that her wires hold.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Classical Function Sum
open Transform (CorruptingAttacker DecapsAnswer RequestAnswer Name)
variable [Transform.KeyLength] {lm n c c' : ℕ} {C Ω κ ι : Type}

/-- Her oracles in each situation, and the costs of her queries. -/
structure Surroundings (lm : ℕ) (C Ω : Type) where
  hash : Ω → Transform.Hash lm
  decaps : Ω → Name → Bits C → Bits DecapsAnswer
  request : Ω → Transform.Request → Name → Bits RequestAnswer
  (h h' d : ℕ)

/-- The wires hold the string `x`. -/
def Has (K : Set (Ω → Bit)) (x : Ω → Bits κ) : Prop := ∀ i, (fun ω => x ω i) ∈ K

omit [Transform.KeyLength] in
theorem Has.mono {K K' : Set (Ω → Bit)} {x : Ω → Bits κ} (has : Has K x) (more : K ⊆ K') : Has K' x :=
  fun i => more (has i)

/-- From the memory `m`, an attacker of cost `c` makes the requests `log` and outputs `out`. -/
def Can (E : Surroundings lm C Ω) (c : ℕ) (K : Set (Ω → Bit)) (m : Ω → Memory) (out : Ω → Bit)
    (log : Ω → List (Transform.Request × Name)) : Prop :=
  ∀ (ι : Type) (y : Ω → Bits ι), K ⊆ Set.range (fun i ω => y ω i) →
    ∃ M : CorruptingAttacker lm Empty C ι, M.cost E.h E.h' E.d ≤ c ∧
      ∀ ω G, M.run (E.hash ω) G (E.decaps ω) (E.request ω) (y ω) (m ω) = (out ω, log ω)

/-- She can do so once she also has the string `x`. -/
def After (E : Surroundings lm C Ω) (x : Ω → Bits κ) (c : ℕ) (K : Set (Ω → Bit)) (m : Ω → Memory)
    (out : Ω → Bit) (log : Ω → List (Transform.Request × Name)) : Prop :=
  ∀ K', K ⊆ K' → Has K' x → Can E c K' m out log

variable {E : Surroundings lm C Ω} {K : Set (Ω → Bit)} {m : Ω → Memory} {out : Ω → Bit}
  {log : Ω → List (Transform.Request × Name)}

omit [Transform.KeyLength] in
theorem Has.wires {x : Ω → Bits κ} (has : Has K x) {y : Ω → Bits ι}
    (held : K ⊆ Set.range fun i ω => y ω i) : ∃ σ : κ → ι, ∀ ω, y ω ∘ σ = x ω := by
  choose σ same using fun i => held (has i)
  exact ⟨σ, fun ω => funext fun i => congrFun (same i) ω⟩

theorem After.attacker {x : Ω → Bits κ} (next : After E x c K m out log) {y : Ω → Bits ι}
    (held : K ⊆ Set.range fun i ω => y ω i) :
    ∃ M : CorruptingAttacker lm Empty C (κ ⊕ ι), M.cost E.h E.h' E.d ≤ c ∧
      ∀ ω G, M.run (E.hash ω) G (E.decaps ω) (E.request ω) (x ω ⧺ y ω) (m ω) = (out ω, log ω) :=
  next (Set.range fun i ω => (x ω ⧺ y ω) i) (fun _ h => (held h).elim fun i same => ⟨inr i, same⟩)
    (fun i => ⟨inl i, rfl⟩) _ (fun ω => x ω ⧺ y ω) subset_rfl

namespace Can

theorem mono (can : Can E c K m out log) (le : c ≤ c') : Can E c' K m out log :=
  fun ι y held => (can ι y held).imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem output (has : out ∈ K) : Can E 0 K m out fun _ => [] := fun _ y held => by
  obtain ⟨i, rfl⟩ := held has
  exact ⟨.out i, le_rfl, fun _ _ => rfl⟩

theorem gate (op : Bit → Bit → Bit) {f g : Ω → Bit} (hf : f ∈ K) (hg : g ∈ K)
    (next : Can E c (insert (fun ω => op (f ω) (g ω)) K) m out log) : Can E (c + 1) K m out log := by
  intro ι y held
  obtain ⟨i, rfl⟩ := held hf
  obtain ⟨j, rfl⟩ := held hg
  obtain ⟨M, cost, run⟩ := next (Option ι) (fun ω o => o.elim (op (y ω i) (y ω j)) (y ω))
    (Set.insert_subset ⟨none, rfl⟩ fun _ h => (held h).elim fun i same => ⟨some i, same⟩)
  exact ⟨.gate op i j M, Nat.succ_le_succ cost, run⟩

theorem gates (op : Fin n → Bit → Bit → Bit) {x y : Ω → Bits (Fin n)} (hx : Has K x) (hy : Has K y)
    (next : After E (fun ω i => op i (x ω i) (y ω i)) c K m out log) : Can E (c + n) K m out log := by
  have missing (s : Finset (Fin n)) : ∀ K', K ⊆ K' → (∀ i ∉ s, (fun ω => op i (x ω i) (y ω i)) ∈ K') →
      Can E (c + s.card) K' m out log := by
    induction s using Finset.induction_on with
    | empty => exact fun K' more done => next K' more fun i => done i (Finset.notMem_empty i)
    | insert i s new ih =>
      intro K' more done
      rw [Finset.card_insert_of_notMem new]
      refine gate (op i) (more (hx i)) (more (hy i)) (ih _ (fun _ h => .inr (more h)) fun j hj => ?_)
      obtain rfl | other := eq_or_ne j i
      · exact .inl rfl
      · exact .inr (done j (by simp [other, hj]))
  simpa using missing .univ K subset_rfl (by simp)

theorem load (name : List ℕ) (address : List κ) (n : ℕ) {x : Ω → Bits κ} (hx : Has K x)
    (next : After E (fun ω (i : Fin n) => (m ω (name, address.map (x ω))).getD i 0) c K m out log) :
    Can E (c + (address.length + n + 1)) K m out log := fun _ y held => by
  obtain ⟨σ, same⟩ := hx.wires held
  obtain ⟨M, cost, run⟩ := next.attacker held
  refine ⟨.load name (address.map σ) n M, Nat.add_le_add cost (by simp), fun ω G => ?_⟩
  rw [CorruptingAttacker.run, List.map_map, same]
  exact run ω G

theorem store {κ' : Type} (name : List ℕ) (address : List κ) (word : List κ') {x : Ω → Bits κ}
    {z : Ω → Bits κ'} (hx : Has K x) (hz : Has K z)
    (next : Can E c K (fun ω => update (m ω) (name, address.map (x ω)) (word.map (z ω))) out log) :
    Can E (c + (address.length + word.length + 1)) K m out log := fun ι y held => by
  obtain ⟨σ, sameAddress⟩ := hx.wires held
  obtain ⟨τ, sameWord⟩ := hz.wires held
  obtain ⟨M, cost, run⟩ := next ι y held
  refine ⟨.store name (address.map σ) (word.map τ) M, Nat.add_le_add cost (by simp), fun ω G => ?_⟩
  rw [CorruptingAttacker.run, List.map_map, List.map_map, sameAddress, sameWord, ← run ω G]
  exact congrArg _ (funext fun p => (update_apply ..).symm)

theorem hash {x : Ω → Bits (Transform.HashInput lm)} (hx : Has K x)
    (next : After E (fun ω => E.hash ω (x ω)) c K m out log) : Can E (c + E.h) K m out log := by
  intro _ y held
  obtain ⟨σ, same⟩ := hx.wires held
  obtain ⟨M, cost, run⟩ := next.attacker held
  exact ⟨.hash σ M, Nat.add_le_add_right cost _, fun ω G => by
    rw [CorruptingAttacker.run, same, run]⟩

theorem decaps {name : Ω → Name} {ct : Ω → Bits C} (hname : Has K name) (hct : Has K ct)
    (next : After E (fun ω => E.decaps ω (name ω) (ct ω)) c K m out log) :
    Can E (c + E.d) K m out log := fun _ y held => by
  obtain ⟨σ, sameName⟩ := hname.wires held
  obtain ⟨τ, same⟩ := hct.wires held
  obtain ⟨M, cost, run⟩ := next.attacker held
  exact ⟨.dec σ τ M, Nat.add_le_add_right cost _, fun ω G => by
    rw [CorruptingAttacker.run, sameName, same, run]⟩

theorem request (k : Transform.Request) {name : Ω → Name} (hname : Has K name)
    (next : After E (fun ω => E.request ω k (name ω)) c K m out log) :
    Can E (c + 2 ^ 10) K m out fun ω => (k, name ω) :: log ω := fun _ y held => by
  obtain ⟨σ, same⟩ := hname.wires held
  obtain ⟨M, cost, run⟩ := next.attacker held
  exact ⟨.ask k σ M, Nat.add_le_add_right cost _, fun ω G => by
    rw [CorruptingAttacker.run, same, run]; rfl⟩

end Can

/-! ## Tables -/

/-- The memory `name` holds the function `f`. -/
def Holds [Fintype κ] (m : Ω → Memory) (name : List ℕ) (f : Ω → Bits κ → Bits (Fin n)) : Prop :=
  ∀ ω q (i : Fin n), (m ω (name, Finset.univ.toList.map q)).getD i 0 = f ω q i

omit [Transform.KeyLength] in
theorem Holds.congr [Fintype κ] {m' : Ω → Memory} {name : List ℕ} {f : Ω → Bits κ → Bits (Fin n)}
    (holds : Holds m name f) (same : ∀ ω a, m' ω (name, a) = m ω (name, a)) : Holds m' name f :=
  fun ω q i => by rw [same]; exact holds ω q i

theorem Can.lookUp [Fintype κ] {name : List ℕ} {f : Ω → Bits κ → Bits (Fin n)} (holds : Holds m name f)
    {x : Ω → Bits κ} (hx : Has K x) (next : After E (fun ω => f ω (x ω)) c K m out log) :
    Can E (c + (Fintype.card κ + n + 1)) K m out log :=
  (Can.load (c := c) name Finset.univ.toList n hx fun K' more has =>
    next K' more fun i => (funext fun ω => holds ω (x ω) i) ▸ has i).mono (by simp)

/-- Fill an empty memory with the values `value u`, at fixed addresses. -/
theorem Can.table [Fintype κ] {U : ℕ} (name : List ℕ) {key : Fin U → Bits κ} (distinct : Injective key)
    {value : Ω → Fin U → Bits (Fin n)} (constants : ∀ b : Bit, (fun _ => b) ∈ K)
    (has : ∀ u, Has K (value · u)) (empty : ∀ ω a, m ω (name, a) = [])
    (next : ∀ m' : Ω → Memory, Holds m' name (fun ω => extend key (value ω) 0) →
      (∀ other ≠ name, ∀ ω a, m' ω (other, a) = m ω (other, a)) → Can E c K m' out log) :
    Can E (c + U * (Fintype.card κ + n + 1)) K m out log := by
  let place (q : Bits κ) : List ℕ × List Bit := (name, Finset.univ.toList.map q)
  have different : Injective place := fun q q' same =>
    funext fun i => List.map_inj_left.1 (congrArg Prod.snd same) i (by simp)
  have missing (s : Finset (Fin U)) : ∀ m' : Ω → Memory,
      (∀ u ∉ s, ∀ ω, m' ω (place (key u)) = (List.finRange n).map (value ω u)) →
      (∀ p, (∀ u, p ≠ place (key u)) → ∀ ω, m' ω p = m ω p) →
      Can E (c + s.card * (Fintype.card κ + n + 1)) K m' out log := by
    induction s using Finset.induction_on with
    | empty =>
      refine fun m' done rest => (next m' (fun ω q i => ?_) fun other ne ω a =>
        rest _ (fun _ same => ne (congrArg Prod.fst same)) ω).mono (Nat.le_add_right ..)
      change (m' ω (place q)).getD i 0 = extend key (value ω) 0 q i
      by_cases listed : ∃ u, key u = q
      · obtain ⟨u, rfl⟩ := listed
        rw [done u (Finset.notMem_empty u), distinct.extend_apply]
        simp
      · rw [rest _ fun u same => listed ⟨u, (different same).symm⟩, extend_apply' _ _ _ listed]
        exact congrArg (List.getD · i 0) (empty ω _)
    | insert u s new ih =>
      refine fun m' done rest => (Can.store name Finset.univ.toList (List.finRange n)
        (x := fun _ => key u) (fun _ => constants _) (has u) (ih _ (fun v hv ω => ?_)
        fun p other ω => (update_of_ne (other u) _ _).trans (rest p other ω))).mono ?_
      · obtain rfl | other := eq_or_ne v u
        · exact update_self ..
        · exact (update_of_ne (different.ne (distinct.ne other)) _ _).trans
            (done v (by simp [other, hv]) ω)
      · simp [Finset.card_insert_of_notMem new, add_mul, add_assoc]
  simpa using missing .univ m (by simp) fun _ _ _ => rfl

/-! ## Running a program whose queries can be answered -/

/-- The program keeps its memories under names that begin with 0. Those that begin with 1 hold the
tables `t`, from which its queries are answered. -/
theorem Can.program {I : Interface} {W : Type} (O : Ω → I.Oracles) (t : Ω → Memory)
    (requests : (Σ k, Bits (I.Query k)) → List (Transform.Request × Name))
    (answers : ∀ (k : I.Kind) {K m q c out log},
      (∀ i ω a, m ω ([1, i], a) = t ω ([1, i], a)) → Has K q →
      After E (fun ω => O ω k (q ω)) c K m out log →
      Can E (c + I.cost k) K m out fun ω => requests ⟨k, q ω⟩ ++ log ω)
    (result : W) (steps : List (Step I W)) (s : Ω → State W)
    (wires : Has K fun ω => (s ω).wires) (own : ∀ ω name a, m ω (0 :: name, a) = (s ω).memory (name, a))
    (tables : ∀ i ω a, m ω ([1, i], a) = t ω ([1, i], a)) :
    Can E (steps.map Step.cost).sum K m (fun ω => (steps.foldl (Step.run (O ω)) (s ω)).wires result)
      fun ω => (queriesOf (O ω) steps (s ω)).flatMap requests := by
  induction steps generalizing K m s with
  | nil => exact output (wires result)
  | cons step steps ih =>
    have write {κ : Type} (place : κ → W) (x : Ω → Bits κ) (K') (more : K ⊆ K') (has : Has K' x) :=
      ih (fun ω => (s ω).write place (x ω)) (fun w => by
        by_cases written : ∃ i, place i = w
        · simpa only [State.write, extend_def, dite_eq_left written] using has _
        · simpa only [State.write, extend_def, dite_eq_right written] using more (wires w)) own tables
    rw [List.map_cons, List.sum_cons, Nat.add_comm]
    cases step with
    | gate op a b r =>
      exact gate op (wires a) (wires b) (write (fun () => r)
        (fun ω () => op ((s ω).wires a) ((s ω).wires b)) _ (Set.subset_insert _ _) fun _ => .inl rfl)
    | @load name address n word =>
      refine load (0 :: name) address n wires ?_
      simp only [own]
      exact write word _
    | store name address word =>
      refine store (0 :: name) address word wires wires
        (ih (fun ω => (Step.store name address word).run (O ω) (s ω)) wires ?_ ?_)
      · simp [Step.run, update_apply, own]
      · simp [tables]
    | ask k query answer =>
      exact answers k (q := fun ω => (s ω).wires ∘ query) tables (fun i => wires (query i))
        (write answer _)

end ShannonKEM.KEM.ManyKeys
