import QuantumSponge.Hashing.QueryCount
import QuantumSponge.Hashing.Bits
import QuantumSponge.Parties.Runs
import QuantumSponge.Parties.Mean
import QuantumSponge.Unpadded

/-! # From paths to hash functions (Lemma 10.2)

The bits of the random oracle and the simulator's hidden bits together make a uniform function on paths. So for a distinguisher of
cost `q`, the two worlds are exactly those of the theorem without padding, on the paths of length at most `q`. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
variable {Φ Φ' Z M Ω G Msg A : Type} {b b' : ℕ} [DecidableEq Msg]

omit [DecidableEq Msg] in
theorem hashQuery_congr {length : Msg → ℕ∞} {H H' : Hash Msg} {T : Finset (Msg × ℕ)}
    (h : ∀ u ∈ T, ∀ i < u.2, i < length u.1 → H (u.1, i) = H' (u.1, i)) [DecidableEq Msg] : hashQuery length H T = hashQuery length H' T :=
  congrArg standardOracle (funext fun u => funext fun i => ite_congr rfl (fun wanted => h u u.2 i wanted.1 wanted.2) fun _ => rfl)

namespace Scheme
variable (C : Scheme Φ Z M Ω G Msg b) [Fintype M]

/-- The function f is uniform. -/
theorem integral_oracleOn {L : ℕ} (g : (C.pathsUpTo L → Word b) → ℝ) :
    ∫ H, (unif (C.pathsUpTo L → Word b)).ex (fun y => g (C.oracleOn H y)) ∂randomOracle Msg = (unif (C.pathsUpTo L → Word b)).ex g := by
  obtain ⟨s, mem⟩ : ∃ s : Finset (Msg × ℕ), ∀ {p : C.pathsUpTo L} {i k}, C.hashBit p i = some k → k ∈ s :=
    ⟨univ.biUnion fun x : C.pathsUpTo L × Fin b => (C.hashBit x.1 x.2).toFinset,
      fun {p i _} h => mem_biUnion.2 ⟨(p, i), mem_univ _, Option.mem_toFinset.2 h⟩⟩
  have depends : DependsOn (C.oracleOn (L := L)) s := fun H H' same => funext₃ fun y p i => by
    simp only [oracleOn, value]
    cases h : C.hashBit p i
    exacts [rfl, same _ (mem h)]
  rw [integral_randomOracle (s := s) fun H H' same => by simp only [depends same],
    ← ex_comp_of_additive (fun x : (s → Bit) × (C.pathsUpTo L → Word b) => C.oracleOn (Function.updateFinset 0 s x.1) x.2) _ _ g,
    ← unif_prod_unif, Law.ex_prod]
  · intro x x'
    funext p i
    simp only [oracleOn, value, Pi.add_apply]
    cases h : C.hashBit p i with
    | none => rfl
    | some k => simp [Function.updateFinset, mem h]
  · refine fun f => ⟨(fun k => C.hashOf ((C.upTo L).extend C.iv f) k, f), funext fun p => funext fun i => ?_⟩
    simp only [oracleOn, value]
    cases h : C.hashBit p i with
    | none => rfl
    | some k => exact (dite_eq_left (mem h)).trans ((hashOf_of_hashBit h _).trans (congrFun (dite_eq_left p.2) i))

variable [Nonempty Φ] [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype Z] [DecidableEq Z]

/-- With a fixed random oracle, the growing simulator is a mixture of simulators of Definition 8.1. -/
theorem acceptance_party [Fintype A] [DecidableEq A] [AddCommGroup A] (shown : Word b → A) (H : Hash Msg) {q : ℕ}
    (D : HashDistinguisher (Z × A) Msg) (cost : D.cost 1 C.mode.cost ≤ q) :
    D.acceptance (C.party shown) H (hashQuery C.length H) = (unif (C.pathsUpTo q → Word b)).ex fun y =>
      D.acceptance ((C.upTo q).simulator shown) (C.oracleOn H y)
        (hashQuery C.length (C.hashOf ((C.upTo q).extend C.iv (C.oracleOn H y)))) := by
  rw [ex_unif, sum_div]
  refine (D.acceptance_eq_sum (S := C.party shown) (S' := (C.upTo q).simulator shown) (k' := C.oracleOn H)
    (O' := fun y => hashQuery C.length (C.hashOf ((C.upTo q).extend C.iv (C.oracleOn H y)))) C.decode
    (fun y => C.amplitude y (fun _ => (0, none), ∅)) (fun _ _ => rfl) (fun _ => C.sum_normSq_decode)
    (fun y _ => C.decode_call H y shown) (fun y T cheap => hashQuery_congr fun u hu i wanted inside => ?_) cost).trans
    (sum_congr rfl fun y _ => ?_)
  · exact hashOf_of_value inside (dite_eq_left (path_mem ((path_prefix_of_lt wanted).length_le.trans
      ((le_sup (f := C.mode.evaluations) hu).trans cheap))))
  · rw [amplitude, norm_prod, ← prod_pow, prod_congr rfl fun p _ => norm_hadamardWord_sq _ _, prod_const, inv_pow, inv_mul_eq_div,
      Fintype.card_fun (α := C.pathsUpTo q), Nat.cast_pow, card_univ]

/-- **Lemma 10.2.** Any hash function that is read from the states of paths inherits the bounds, with one simulator for all costs. -/
theorem simulates [Fintype Φ] [DecidableEq Φ] {c n : ℕ} (capacity : Fintype.card G = 2 ^ c) (rate : 8 + c ≤ b) (e : C.prim.Embedding)
    (close : ∀ t, 4 * t ≤ Fintype.card (Word b) → e.Close t (2 / √(Fintype.card (Word b)))) {shown : Word b → Word b'}
    (uses : ∀ t, UsesQueries (C.access (t + 1)) (C.call shown · t) n) :
    Simulates (fun φ z => shown (C.prim.answer φ z)) C.mode (C.simulator uses) c n := by
  refine ⟨fun t => ⟨le_rfl, C.cost_requests _⟩, fun q D cost => ?_⟩
  have ideal : pIdeal (C.simulator uses) D = _ :=
    (congrArg (MeasureTheory.integral _) (funext fun H => C.acceptance_party shown H D cost)).trans
    (C.integral_oracleOn fun f => D.acceptance ((C.upTo q).simulator shown) f (hashQuery C.length (C.hashOf ((C.upTo q).extend C.iv f))))
  rw [ideal]
  exact (C.upTo q).withinBounds (U := fun T : Finset (Msg × ℕ) => T) (B := fun T => Word (T.sup Prod.snd)) capacity
    (by simpa [capacity, pow_add] using Nat.pow_le_pow_right two_pos rate) e close shown
    ZModModule.add_self (fun _ => ZModModule.add_self)
    (fun T u f i => if i.val < u.val.2 ∧ i.val < C.length u.val.1 then C.hashOf f (u.val.1, i) else 0) C.mode.cost
    (fun T u cheap => readsPath (le_sup (f := C.mode.evaluations) u.2) cheap) D cost

end Scheme

/-- The same construction, described over another primitive that has the same distribution. -/
theorem Simulates.map [Finite Φ] [Nonempty Φ] [Finite Φ'] [Nonempty Φ'] [Fintype Z] [DecidableEq Z] {answer : Φ → Z → Word b}
    {C : Mode Φ Msg} {S : Simulator (Z × Word b) C.length} {c n : ℕ} (h : Simulates answer C S c n) (π : Φ → Φ')
    (uniform : ∀ g, (unif Φ).ex (fun φ => g (π φ)) = (unif Φ').ex g) {answer' : Φ' → Z → Word b} {hash : Φ' → Hash Msg}
    {evaluations : Msg × ℕ → ℕ} (answers : ∀ φ, answer' (π φ) = answer φ)
    (hashes : ∀ φ m (i : ℕ), i < C.length m → hash (π φ) (m, i) = C.hash φ (m, i)) (costs : ∀ x, evaluations x = C.evaluations x) :
    Simulates answer' ⟨hash, C.length, evaluations⟩ S c n := by
  obtain rfl : evaluations = C.evaluations := funext costs
  have runs (φ O o) {W : Type} [Fintype W] (D : Distinguisher (Z × Word b) (HashRegister (Msg := Msg)) W) :
      ∀ t (ψ : Ket (W × Unit)), D.probFrom (.oracle answer') (π φ) O o t ψ = D.probFrom (.oracle answer) φ O o t ψ := by
    induction D with
    | output => exact fun _ _ => rfl
    | measure _ _ _ ih => exact fun _ _ => sum_congr rfl fun i _ => ih i _ _
    | call _ ih => exact fun _ _ => by simp only [Distinguisher.probFrom, answers]; exact ih _ _
    | hash _ _ ih => exact fun _ _ => ih _ _
  refine ⟨h.1, fun q D cost => ?_⟩
  have real : pReal ⟨hash, C.length, C.evaluations⟩ (.oracle answer') D = pReal C (.oracle answer) D :=
    (uniform _).symm.trans (Law.ex_congr _ fun φ => (runs φ _ _ D _ _).trans
      (congrArg (D.acceptance (.oracle answer) φ) (funext fun T => hashQuery_congr fun u _ i _ => hashes φ u.1 i)))
  rw [real]
  exact h.2 q D cost

end QuantumSponge
