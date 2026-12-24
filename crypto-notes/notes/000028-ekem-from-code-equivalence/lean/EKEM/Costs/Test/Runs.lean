import EKEM.Costs.Test.Host
import EKEM.Machine.Attacker
import EKEM.Hashing.Headers
import EKEM.Scheme.KeyEncoding
import EKEM.Statements

/-! # Step 6: generating the keys and making the runs -/

noncomputable section
namespace EKEM
open Complexity
set_option synthInstance.maxSize 2048

variable {A : Program Query} {c : Computer} {U T Q m : ℕ}

/-- A program without queries is never interrupted. -/
theorem Program.caughtFrom_of_no_queries (h : A.CostsAtMost queries 0) {W Z target input t l M s ψ} :
    A.caughtFrom W Z target input t l M s ψ = 0 := by
  obtain ⟨_, le, -⟩ := h
  induction t generalizing l M ψ with
  | zero => cases l <;> rfl
  | succ t ih =>
    obtain _ | l := l
    · rfl
    have zero : queries (A.instr l).operation = 0 := Finset.sum_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_right
      (Nat.le_zero.1 le)) l (Finset.mem_univ l)
    rw [A.caughtFrom_elementary (by revert zero; cases (A.instr l).operation <;> simp [queries]) default]
    simp only [ih, Finset.sum_const_zero, mul_zero]

/-- Accept only if the first bit of a table is 1. -/
theorem Samples.andEntry {X α κ : Type} [Bits α] {hash : X → Hash} {table : κ → X → ℕ → Bool} {u : X → α}
    {f : X → Law Bool} {t : ℕ} (h : Samples c hash table u f t) (k : κ) :
    Samples c hash table u (fun x => (f x).map (table k x 0 && ·)) (t + (4 * len α + 24)) := by
  let Γ : Access (X × Bool) := ⟨.classical, fun p => hash p.1, Set.range fun k p => table k p.1⟩
  have given : Computes Γ (wires fun p => (u p.1, p.2)) (fun p => (u p.1, p.2)) 0 := .stored le_rfl
  have entry := Computes.entry (Γ := Γ) (S := wires fun p => (u p.1, p.2)) (q := fun _ (_ : Fin 0) => false) rfl
    (Nat.zero_le _) (Set.mem_range_self k) fun _ ⟨j, _⟩ => Fin.elim0 j.1
  exact (h.bind (.of_computes (entry.and (given.free (·.2))))).mono (by add_up)

namespace Test

/-- What the runs start from: whether the embedding succeeded, the first code, and the key. -/
structure Start (pattern : ℕ → Bool) where
  ok : Bool
  first : FirstCode
  key : Key

/-- The first code is stored as the hash value in which it is planted. -/
def Start.parts {pattern} (e : Start pattern) : Bool × (Fin maxQuery → Bool) × Key :=
  (e.ok, fun k => plant e.first pattern k, e.key)

instance {pattern} : Bits (Start pattern) := .comap Start.parts

theorem Start.straight {α : Type} [Bits α] {pattern t} (e : α → Start pattern) (h : Straight (fun x => (e x).parts) t) :
    Straight e t := h

theorem len_start {pattern} : len (Start pattern) ≤ 2 ^ 34 := by
  change len (Bool × (Fin maxQuery → Bool) × PublicKey × DualRows × DualRows) ≤ _
  add_up [len_dualRows, maxQuery_def, len_publicKey]

/-- Three independent oracles, and the start. -/
structure Situation (a : Advice U) (i : Fin U) (length : ∀ j, (a.seed j).length = 512) where
  (H f fresh : Hash)
  start : Start a.pattern

/-- The four tables. The last has one bit, which says that nothing has aborted. -/
inductive Table
  | input | entries | messages | ok

instance : Fintype Table := ⟨⟨{.input, .entries, .messages, .ok}, by simp⟩, fun k => by cases k <;> simp⟩

def Table.size (U : ℕ) : Table → ℕ
  | .input => U * keyLength
  | .entries => U * 2 ^ 33
  | .messages => U * maxChallenges * 2 ^ 10
  | .ok => 1

theorem len_tables (U : ℕ) : len (∀ k : Table, Fin (k.size U) → Bool) ≤ 520 * 2 ^ 33 * U + 1 := by
  have sum (N : Table → ℕ) : len (∀ k, Fin (N k) → Bool) = N .input + (N .entries + (N .messages + N .ok)) := by
    simp only [len_pi (ι := Table), len_fun, len_bool, Fintype.card_fin, Nat.mul_one]
    rfl
  rw [sum]
  put_sizes [Table.size.eq_1, Table.size.eq_2, Table.size.eq_3, Table.size.eq_4, keyLength_def, maxChallenges_def]
  linarith only [U.zero_le]

namespace Situation
variable {a : Advice U} {i : Fin U} {length : ∀ j, (a.seed j).length = 512} (x : Situation a i length)

def planted : Hash := Function.update x.H (header 9 (a.seed i)) (plant x.start.first a.pattern)

def hash : Hash := revealingTags x.f x.planted

def key (j : Fin U) : Bool × Key :=
  if j = i then (x.start.ok, x.start.key) else
    honest (Classical.choice ⟨x.start.key.1⟩) (length j) (a.mask j) (firstCode x.hash (a.seed j))

def fixed : Fixed U := ⟨fun j => (x.key j).2, a.message, x.planted, x.f, x.fresh⟩

def ok : Bool := ∀ j, (x.key j).1 = true

def tables : ∀ k : Table, Fin (k.size U) → Bool
  | .input => fun l => padded x.fixed.sim.input l
  | .entries => x.fixed.entries
  | .messages => x.fixed.messages
  | .ok => fun _ => x.ok

theorem simulation_eq (ok : x.start.ok = true) :
    a.simulation i x.start.first (source x.start.key) x.H x.f x.fresh = if x.ok then some x.fixed.sim else none := by
  have same : expand x.planted = expand x.hash := expand_congr fun y nine => funext fun k =>
    (ite_eq_right fun tag => by rw [tag.1, domain_header] at nine; omega).symm
  have each (j) : (if j = i then some (source x.start.key) else honestSource x.planted (a.seed j) (a.mask j)) =
      if (x.key j).1 then some (source (x.key j).2) else none := by
    by_cases eq : j = i
    · simp [key, eq, ok]
    · rw [key, ite_eq_right eq, ite_eq_right eq, ← honestSource_eq, honestSource, honestSource, same]
  change (allSome fun j => if j = i then _ else honestSource x.planted _ _).map _ = _
  simp only [each, Situation.ok, decide_eq_true_eq]
  by_cases all : ∀ j, (x.key j).1 = true
  · simp [allSome, all, fixed, Fixed.sim, planted]
  · rw [ite_eq_right all, allSome, dite_eq_right (by simpa using all)]
    rfl

theorem padded_input : padded (.ofFn (x.tables .input)) = padded x.fixed.sim.input := by
  refine congrArg padded (first_eq_ofFn.symm.trans (first_padded ?_))
  have each (j) : (x.fixed.sim.pk j).encode.length = keyLength :=
      keyLength_def ▸ PublicKey.length_encode (x.key j).2.1.2
  simp [Simulation.input, Function.comp_def, each, Table.size]

theorem padded_ok : padded (.ofFn (x.tables .ok)) 0 = x.ok := (padded_ofFn _).trans (dite_eq_left Nat.one_pos)

variable {X : Type} {Γ : Access X} {S : Set (X → F2)} {x : X → Situation a i length}

theorem computes_key (mode : Γ.mode = .classical) (asks : Asks Γ S fun y => (x y).hash)
    (start : Computes Γ S (fun y => (x y).start.parts) 0) (spare : Nonempty ValidKey) (j : Fin U) :
    Computes Γ S (fun y => (((x y).key j).1, stored (x y).hash ((x y).key j).2)) (220 * 9514 ^ 3 + 279 * 2 ^ 36) := by
  by_cases eq : j = i <;> simp only [key, eq, ite_true, ite_false]
  · have seed : Writes Γ S (fun y => (x y).start.key.1.1.seed) 512 0 :=
      Computes.writes _ (start.free fun e (k : Fin 512) => padded e.2.2.1.1.seed k :)
        fun y => (x y).start.key.1.2.length_seed
    exact ((start.free (·.1)).pair ((computes_firstCode mode asks seed).share fun _ sub code =>
      computes_stored mode (asks.weaken sub) ((start.weaken sub).free (·.2.2)) code)).mono (by omega)
  · refine ((computes_firstCode mode asks (.const (a.seed j))).share fun _ sub code =>
      (computes_honest (Classical.choice spare) (length j) (a.mask j) mode code).share fun _ sub' key =>
        (key.free (·.1)).pair (computes_stored mode (asks.weaken (sub.trans sub')) (key.free (·.2)) ?_)).mono (by omega)
    simpa only [seed_honest] using code.weaken sub'

theorem computes_tables (mode : Γ.mode = .classical) (asks : Asks Γ S fun y => (x y).hash)
    (start : Computes Γ S (fun y => (x y).start.parts) 0) (spare : Nonempty ValidKey) :
    Computes Γ S (fun y => (x y).tables) (U * (243 * 9514 ^ 3)) := by
  refine ((Computes.vector (computes_key mode asks start spare)).share (t := 5 * U) fun S' _ keys =>
    ?_).mono (by linarith)
  have input : Computes Γ S' (fun y => (x y).tables .input) 0 :=
    (((Writes.flatMap (List.finRange U) fun j => (keys.free fun v => (v j).2.1).ofFn).congr fun y => by
      rw [Simulation.input, List.ofFn_eq_map (f := (x y).fixed.sim.pk), List.flatMap_map]
      exact congrArg (List.flatMap · _) (funext fun j => first_eq_ofFn.symm.trans
        (first_padded (keyLength_def ▸ PublicKey.length_encode ((x y).key j).2.1.2)))).bits _).mono (Nat.mul_zero _).le
  have entries : Computes Γ S' (fun y => (x y).tables .entries) 0 := keys.free fun v => tableOf 33 fun j => (v j).2.2
  have messages : Computes Γ S' (fun y => (x y).tables .messages) 0 :=
    .const (tableOf 10 fun c => a.message (finProdFinEquiv.symm c))
  have all : HasCirc (fun v : Fin U → Bool => decide (∀ j, v j = true)) (Fintype.card (Fin U) * (0 + 1)) :=
    .decideForall (f := fun j (v : Fin U → Bool) => v j) fun j => (IsProj.apply j).hasCirc
  have ok : Computes Γ S' (fun y => (x y).tables .ok) _ :=
    (((keys.free fun v j => (v j).1).circuit all).free fun b (_ : Fin 1) => b :)
  refine ((input.pair (entries.pair (messages.pair ok))).bind (t := 0) (.stored (wires_subset.2 ?_))).mono (by simp)
  rintro ⟨_ | _ | _ | _, j⟩
  exacts [.inr ⟨Sum.inl j, rfl⟩, .inr ⟨Sum.inr (Sum.inl j), rfl⟩, .inr ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩,
    .inr ⟨Sum.inr (Sum.inr (Sum.inr j)), rfl⟩]

/-- The result of the runs, for given oracles. -/
def result (A : Program Query) (T m : ℕ) (x : Situation a i length) : Law Bool :=
  (coin (atLeastOnce m (x.fixed.sim.caught A T i))).map (x.ok && ·)

def named (name : Fin 3 → List Bool) (p : Hash × Start a.pattern) : Situation a i length :=
  ⟨under (name 0) p.1, under (name 1) p.1, under (name 2) p.1, p.2⟩

theorem samples_result (runs : c.Runs A) (fits : A.QueriesFit maxQuery) (few : U ≤ 2 ^ 32)
    (steps : A.CostsAtMost (fun _ => 1) T) (asked : A.CostsAtMost queries Q) (hQ : 1 ≤ Q) (hm : 1 ≤ m)
    (spare : Nonempty ValidKey) {name : Fin 3 → List Bool} (short : ∀ k, (name k).length = 1024) :
    Samples c Prod.fst (fun k : Empty => k.elim) Prod.snd (fun p => (named name p : Situation a i length).result A T m)
      (m * (T + Q * T₀) + U * T₀ + 2 ^ 40) := by
  let x : Hash × Start a.pattern → Situation a i length := named name
  let table (k : Table) (p : Hash × Start a.pattern) := padded (.ofFn ((x p).tables k))
  have asks {Y : Type} (π : Y → Hash × Start a.pattern) {mode tables S}
      (start : Computes ⟨mode, fun y => (π y).1, tables⟩ S (fun y => (π y).2) 0) :
      Asks ⟨mode, fun y => (π y).1, tables⟩ S fun y => (x (π y)).hash :=
    ((Asks.under (name 0) (short 0).le).update _ length_header
      ((start.free Start.parts fun j => bit_mem_inputs (α := Start a.pattern) j).free (·.2.1))).revealingTags
      (.under (name 1) (short 1).le)
  have answers := answers_host i (hash := Prod.fst) (table := table) .input (arg := Prod.snd)
      (d := fun p => (x p).fixed)
    len_start fun π mode S start => ⟨few, asks π start, (Asks.under (name 1) (short 1).le).mono,
      (Asks.under (name 2) (short 2).le).mono, ⟨.entries, rfl⟩, ⟨.messages, rfl⟩⟩
  have repeated := (answers.samples runs fits steps (steps.add_mul asked (499 * 9514 ^ 3)) (Nat.le_add_right ..)
    (by simp [queries])).atLeastOnce answers.caught_bounds m hm
  refine ((Samples.withTables (computes_tables (x := x) rfl (asks id (.stored le_rfl)) (.stored fun _ h => h) spare)
    (repeated.andEntry .ok)).congr fun p => ?_).mono ?_
  · simp only [Host.caught, host, table, padded_input, padded_ok]
    rfl
  · put_sizes [len_prod, len_bool, T₀.eq_1]
    linarith only [len_start (pattern := a.pattern), len_tables U, Nat.mul_le_mul_left m hQ, Nat.zero_le U,
      Nat.zero_le m]

end Situation
end Test
end EKEM
