import BlackBoxHypothesis.Property
import BlackBoxHypothesis.RunningTests
import Shared.Complexity.Circuit.PPoly
import Shared.Complexity.Classes.Advice

/-!
# It is easy from a circuit (Lemma 5.3)

*Read the circuit to find the key, and run it to check.* The extractor, with the strings of a discrepancy set as its random bits,
gives a list of candidates that includes any matching key. Each candidate is then checked by running the tests.

The two steps need not use the same circuit. We let the algorithm read any circuit that is close to the function, and check against an
oracle. That is also what Proposition 6.1 needs.
-/

noncomputable section

namespace BlackBoxHypothesis.ExtractableFamily

open Complexity Cryptography ApproximateObfuscation DiscrepancySets

variable (F : ExtractableFamily) (A : DiscrepancySets)

/-! ## Reading the circuit -/

theorem exists_widen : ∃ widen : ∀ p : ℕ × BoolCircuit, Netlist (Fin (F.inputs p.1)) (Fin (F.outputs p.1)),
    PTime enc widen ∧ ∀ p, (widen p).run = F.vector p.1 p.2.fn :=
  PTime.exists_netlist (e := enc) (f := fun p : ℕ × BoolCircuit => F.vector p.1 p.2.fn) (by ptime)

/-- From a circuit `C` for `h`, the circuit `C̃` for `h̃`. -/
def widen (n : ℕ) (C : BoolCircuit) : Netlist (Fin (F.inputs n)) (Fin (F.outputs n)) := F.exists_widen.choose (n, C)

theorem run_widen (n : ℕ) (C : BoolCircuit) : (F.widen n C).run = F.vector n C.fn := F.exists_widen.choose_spec.2 (n, C)

@[ptime] theorem ptime_widen {α : Type} {e : α → Tree} {n : α → ℕ} {C : α → BoolCircuit} (hn : PTime e n) (hC : PTime e C) :
    PTime e fun a => F.widen (n a) (C a) := F.exists_widen.choose_spec.1.pull (fun a => (n a, C a)) (hn.pair hC)

/-- The indicator of `Ext(C̃) = k`, as a function of the extractor's random bits. -/
def finds {n : ℕ} (k : F.Key n) (C : BoolCircuit) : BoolFun :=
  ⟨F.coins ⟨n, F.widen n C⟩, fun r => if F.extract ⟨n, F.widen n C⟩ r = k then 1 else 0⟩

/-- The size `t` is large enough for everything that the algorithm measures when its circuits have size `s`. -/
structure Suffices (s t : ℕ) : Prop where
  thresholds : ∀ n < s, 3 * (2 * F.q n) ≤ t
  finds : ∀ n < s, ∀ (k : F.Key n) (C : BoolCircuit), C.size ≤ s → (F.finds k C).HasSize t
  err : ∀ n < s, ∀ (k : F.Key n) (h : BoolFun), h.HasSize s → (F.err k (F.vector n h)).HasSize t

theorem exists_budget : ∃ budget : ℕ → ℕ, PolyTime budget ∧ ∀ s, F.Suffices s (budget s) := by
  have short := F.smallIf_key.prod smallIf_size_le
  obtain ⟨c, finds⟩ := exists_size_bound short (fun p r => if F.extract ⟨p.1.1, F.widen p.1.1 p.2⟩ r = p.1.2 then 1 else 0)
    (F.coins_efficient.call (by ptime)) (by ptime [F.extract_efficient.call])
  obtain ⟨d, err⟩ := exists_size_bound short (N := fun p => F.inputs p.1.1)
    (fun p => (F.err p.1.2 (F.vector p.1.1 p.2.fn)).eval) (by ptime) (by dsimp only [err]; ptime)
  refine ⟨fun s => poly c s + poly d s + 6 * (Finset.range s).sup F.q, PTime.polyTime (by ptime), fun s => ?_⟩
  constructor <;> dsimp only
  · intro n lt
    have := Finset.le_sup (f := F.q) (Finset.mem_range.2 lt)
    omega
  · exact fun n lt k C small => (finds s (⟨n, k⟩, C) ⟨lt, small⟩).mono (by omega)
  · rintro n lt k _ ⟨C, rfl, small⟩
    exact (err s (⟨n, k⟩, C) ⟨lt, small⟩).mono (by omega)

/-- On circuits of size `s`, the algorithm uses the sets up to this polynomial size. -/
def budget : ℕ → ℕ := F.exists_budget.choose

theorem suffices_budget (s : ℕ) : F.Suffices s (F.budget s) := F.exists_budget.choose_spec.2 s

@[ptime] theorem ptime_budget {α : Type} {e : α → Tree} {s : α → ℕ} (hs : PTime e s) : PTime e fun a => F.budget (s a) :=
  F.exists_budget.choose_spec.1.call hs

/-- The candidate keys: what the extractor outputs on `C̃` when each string of a discrepancy set serves as its random bits. -/
def candidates (s : ℕ) (C : BoolCircuit) (n : ℕ) : List (F.Key n) :=
  (A.set (lastTest (F.budget s))).map fun r => F.extract ⟨n, F.widen n C⟩ fun i => r.getD i 0

/-- A key for which the circuit has a low error rate is among the candidates. -/
theorem mem_candidates {n s : ℕ} {k : F.Key n} {C : BoolCircuit} (lt : n < s) (small : C.size ≤ s)
    (low : F.errorRate k (F.vector n C.fn) ≤ 1 / F.q n) : k ∈ F.candidates A s C n := by
  have long := le_two_pow_lastTest (F.budget s)
  have often : 9 / 10 ≤ (F.finds k C).acceptance := by
    simpa [BoolFun.acceptance, finds] using F.extracts n k (F.widen n C) (by rwa [run_widen])
  have accurate : (1 : ℝ) / 2 ^ lastTest (F.budget s) ≤ 1 / 2 := by
    have := (F.suffices_budget s).thresholds n lt
    have := F.q_pos n
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ 2 ^ lastTest (F.budget s)))
  obtain ⟨r, mem, found⟩ := A.exists_accepted (((F.suffices_budget s).finds n lt k C small).mono long) (by linarith)
  exact List.mem_map.2 ⟨r, mem, by simpa [BoolFun.onString, finds] using found⟩

/-- The functions `g̃` and `h̃` are within distance `δ / 2`. -/
def Near (g h : BoolFun) : Prop :=
  ∀ n, h.inputs = F.arity n → distance (F.vector n g) (F.vector n h) ≤ 1 / (2 * F.q n : ℕ)

theorem near_self (h : BoolFun) : F.Near h h := fun n _ => by simp [distance]

/-- **The algorithm is correct.** If some key matches, then a nearby circuit makes few errors, and so the key is a candidate. If no
key matches, then the check rejects whatever the extractor outputs. -/
theorem mem_property_iff {h : BoolFun} {C : BoolCircuit} {s : ℕ} (hasSize : h.HasSize s) (small : C.size ≤ s)
    (near : F.Near C.fn h) : h ∈ F.property A ↔
      ∃ n : Fin s, ∃ k ∈ F.candidates A s C n, F.Matches A k h ∧ h.inputs = F.arity n ∧ BeginsWithOne k.1 := by
  refine ⟨?_, fun ⟨n, k, _, matched, inputs, one⟩ => ⟨n, inputs, k, matched, one⟩⟩
  rintro ⟨n, inputs, k, matched, one⟩
  have lt : n < s := (F.arity_strictMono.id_le n).trans_lt (inputs ▸ hasSize.inputs_lt)
  refine ⟨⟨n, lt⟩, k, F.mem_candidates A lt small ?_, matched, inputs, one⟩
  calc F.errorRate k (F.vector n C.fn)
      ≤ F.errorRate k (F.vector n h) + distance (F.vector n C.fn) (F.vector n h) := F.measures.lipschitz ..
    _ ≤ 1 / (2 * F.q n : ℕ) + 1 / (2 * F.q n : ℕ) := add_le_add matched.errorRate_le (near n inputs)
    _ = 1 / F.q n := F.half_add_half n

/-! ## Running it to check -/

section Time
open Classical

variable {α : Type} {e : α → Tree} {h : α → BoolFun} {C : α → BoolCircuit} {n s : α → ℕ}

private theorem oTime_exists_mem {β : α → Type} [∀ a, Coded (β a)] {O : α → List F2 → F2} {l : ∀ a, List (β a)}
    (p : ∀ a, β a → Prop) (hl : PTime e l) (hp : OTime (ext e β) (fun x => decide (p x.1 x.2)) fun x => O x.1) :
    OTime e (fun a => @decide (∃ b ∈ l a, p a b) (propDecidable _)) O :=
  ((OTime.map (f := fun a b => decide (p a b)) hl hp).apply fun _ results => decide (true ∈ results)).congr fun a => by simp

theorem oTime_vector {x : ∀ a, Str (F.inputs (n a))} (hn : PTime e n) (hx : PTime e x) :
    OTime e (fun a => F.vector (n a) (h a) (x a)) fun a => (h a).onString := by
  have bits : OTime e (fun a => (List.range (F.outputs (n a))).map fun i => (h a).onString (F.address (n a) (x a) i))
      fun a => (h a).onString := .map (by ptime) (OTime.ask (O := fun p : Σ _ : α, ℕ => (h p.1).onString) (by ptime))
  exact (bits.apply fun a l (i : Fin (F.outputs (n a))) => l[i.val]?.getD 0).congr fun a => funext fun i => by simp [vector]

theorem oTime_err {k : ∀ a, F.Key (n a)} {x : α → List F2} (hn : PTime e n) (hk : PTime e k) (hx : PTime e x) :
    OTime e (fun a => (F.err (k a) (F.vector (n a) (h a))).onString (x a)) fun a => (h a).onString := by
  have point : PTime e fun a (i : Fin (F.inputs (n a))) => (x a).getD i 0 := by ptime
  exact ((F.oTime_vector hn point).pair (F.oTime_vector hn (F.ptime_partner hn hk point))).apply
    fun a y => F2.ofBool (F.errs (n a) (k a) (fun i => (x a).getD i 0) y.1 y.2)

/-- Whether a given key matches can be decided from an oracle. -/
theorem oTime_matches {k : ∀ a, F.Key (n a)} (hn : PTime e n) (hk : PTime e k) (hs : PTime e s)
    (sets : PTime e fun a => A.upTo (F.budget (s a))) (lt : ∀ a, n a < s a) (hasSize : ∀ a, (h a).HasSize (s a)) :
    OTime e (fun a => decide (F.Matches A (k a) (h a))) fun a => (h a).onString :=
  oTime_mem_nearlyZero (g := fun a => F.err (k a) (F.vector (n a) (h a))) (q := fun a => 2 * F.q (n a)) (by ptime)
    (F.ptime_budget hs) sets (F.ptime_inputs hn) (F.oTime_err hn.weaken hk.weaken .var)
    (fun a => Nat.mul_pos two_pos (F.q_pos _)) (fun a => (F.suffices_budget _).thresholds _ (lt a))
    fun a => (F.suffices_budget _).err _ (lt a) _ _ (hasSize a)

/-- **The algorithm takes polynomial time,** given a nearby circuit to read, an oracle to run, and the sets. -/
theorem oTime_mem_property (inputs : PTime e fun a => (h a).inputs) (hC : PTime e C) (hs : PTime e s)
    (sets : PTime e fun a => A.upTo (F.budget (s a))) (hasSize : ∀ a, (h a).HasSize (s a)) (small : ∀ a, (C a).size ≤ s a)
    (near : ∀ a, F.Near (C a).fn (h a)) : OTime e (fun a => decide (h a ∈ F.property A)) fun a => (h a).onString := by
  have coins := ptime_set_lastTest (F.ptime_budget hs) sets
  have read : PTime (ext e fun a => Fin (s a)) fun p => F.candidates A (s p.1) (C p.1) p.2 := by
    unfold candidates
    ptime [F.extract_efficient.call, F.coins_efficient.call]
  have check : OTime (ext (ext e fun a => Fin (s a)) fun p => F.Key p.2) (fun p => decide (F.Matches A p.2 (h p.1.1)))
      fun p => (h p.1.1).onString :=
    F.oTime_matches A (by ptime) .var hs.weaken.weaken sets.weaken.weaken (fun p => p.1.2.2) fun p => hasSize p.1.1
  refine (oTime_exists_mem (l := fun a => List.finRange (s a))
    (fun a n => ∃ k ∈ F.candidates A (s a) (C a) n, F.Matches A k (h a) ∧ (h a).inputs = F.arity n ∧ BeginsWithOne k.1)
    (by ptime) (oTime_exists_mem _ read ?_)).congr fun a => ?_
  · exact (check.apply fun p matched => matched && decide ((h p.1.1).inputs = F.arity p.1.2 ∧ BeginsWithOne p.2.1)).congr
      fun p => by simp
  · simp [F.mem_property_iff A (hasSize a) (small a) (near a)]

/-- A circuit can serve in both roles. -/
theorem pdec_mem_property (hC : PTime e C) (sets : PTime e fun a => A.upTo (F.budget (C a).size)) :
    PDec e fun a => C a ∈ circuitsWith (F.property A) :=
  (F.oTime_mem_property A (h := fun a => (C a).fn) hC.sigmaFst hC (BoolCircuit.ptime_size hC) sets (fun a => (C a).hasSize)
    (fun _ => le_rfl) fun _ => F.near_self _).ptime (BoolCircuit.ptime_onString hC.weaken .var)

end Time

/-- **Lemma 5.3.** If the sets are explicit, then the language is in `P`. -/
theorem mem_P (explicit : A.IsExplicit) : language (circuitsWith (F.property A)) ∈ P :=
  (F.pdec_mem_property A .self (explicit.ptime_upTo (by ptime))).pIn.language_mem

/-- **Lemma 5.3.** In any case it is in `P/poly`, with the sets as advice. -/
theorem mem_PPoly : language (circuitsWith (F.property A)) ∈ PPoly := by
  have advised := F.pdec_mem_property A (e := fun C : BoolCircuit => enc (enc C, A.upTo (F.budget C.size))) (C := fun C => C)
    PTree.self.fst PTree.self.snd
  rw [PPoly_eq_withAdvice]
  exact (PIn.of_advice (n := fun C : BoolCircuit => F.budget C.size) A.upTo A.psize_upTo (by ptime)
    advised.pIn).language_mem

end BlackBoxHypothesis.ExtractableFamily
