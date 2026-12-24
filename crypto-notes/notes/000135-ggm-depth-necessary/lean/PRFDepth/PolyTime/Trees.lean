import PRFDepth.PolyTime.Rules
import PRFDepth.Background.Reductions
import Shared.Complexity.Machines.Universal
/-!
# Machines are decision trees

A machine that runs in polynomial time makes polynomially many calls of polynomial length, so the lower bounds cover it. There
are only countably many machines, so Remark 6.3 covers all of them at once.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared

variable {m r : ℕ → ℕ}

/-- If each question takes one round, then the rounds of the algorithm are those of a tree. -/
theorem inRounds_run {X Y Q A C : Type} {R : C → Type} {w : ℕ} {allowed : C → Prop} (M : OracleAlgorithm X Q A Y) (x : X)
    (oracle : (∀ q, R q) → Q → A) (h : ∀ l, l.length < M.rounds x → InRounds 1 w allowed (oracle · (M.query x l))) :
    InRounds (M.rounds x) w allowed fun O => M.run (oracle O) x := by
  suffices ∀ j ≤ M.rounds x, InRounds j w allowed fun O => M.answers (oracle O) x j from (this _ le_rfl).map (M.output x)
  intro j hj
  induction j with
  | zero => exact .const []
  | succ j ih =>
    refine (((ih (by omega)).bind fun l => (h (l.take j) (by simp; omega)).map (l ++ [·])).of_le (by omega)).congr fun O => ?_
    rw [List.take_of_length_le (by simp), OracleAlgorithm.answers]

theorem length_le_size {U : ℕ → Type} [∀ n, Coded (U n)] (p : Σ n, U n) : p.1 ≤ (enc p).size := by
  show p.1 ≤ (enc p.1).size + (enc p.2).size + 1
  rw [size_enc_nat]
  omega

/-! ## Constructions -/

/-- A list of calls is one round. -/
theorem inRounds_calls (calls : List Point) {S : ℕ} (short : (enc calls).size ≤ S) :
    InRounds 1 S (fun p : Point => p.1 ≤ S) fun f : Oracle m => calls.map f.answer := by
  have one (i : Fin calls.length) : InRounds 1 1 (fun p : Point => p.1 ≤ S) fun f : Oracle m => f.answer calls[i] :=
    (InRounds.call (R := fun p : Point => Str (m p.1)) calls[i]
      ((length_le_size _).trans ((size_enc_le_of_mem (List.getElem_mem _)).trans short))).map (Sigma.mk _)
  exact (((InRounds.parallel one).map List.ofFn).mono le_rfl (by have := length_lt_size_enc calls; omega) fun _ => id).congr
    fun f => List.ext_getElem (by simp) (by simp)

theorem Construction.RunsInPolyTime.hasRounds {F : Construction m} [∀ n, Coded (F.Domain n)] (h : F.RunsInPolyTime r)
    (key : PolyBounded F.keyLength) (input : Bounded enc F.Domain) : F.HasRounds r := by
  obtain ⟨M, ⟨-, -, -, c, short⟩, computes⟩ := h
  have n : PTime (fun x : Σ n, Str (F.keyLength n) × F.Domain n => enc x.1) fun x => x.1 := PTree.self
  have size : PSize (fun x : Σ n, Str (F.keyLength n) × F.Domain n => enc x.1) fun x => x :=
    n.size.pair (.pair ((psize_point (p := fun x : Σ n, Str (F.keyLength n) × F.Domain n => ⟨_, x.2.1⟩)
      (pbound_comp key n.pbound)).of_le fun x => (Nat.le_add_left ..).trans (Nat.le_succ _))
      ((input.pull Sigma.fst .self).psize _))
  obtain ⟨S, hS, le⟩ := exists_polyBounded ((size.add (.const 1)).pow c)
  simp only [codeLength_eq] at short
  refine ⟨S, S, hS, hS, fun n key x => ?_⟩
  have run := inRounds_run M ⟨n, key, x⟩ (fun f : Oracle m => List.map f.answer) fun l hl =>
    inRounds_calls _ ((short _ l hl).trans (le ⟨n, key, x⟩))
  exact (((run.of_le (computes n key x).1).congr (computes n key x).2).map
    fun y (i : Fin (F.outputLength n)) => orZero y.2 i).congr fun _ => funext fun i => dite_eq_left i.2

/-! ## Reductions -/

/-- The answers to a tree's calls, as a machine's oracle. -/
def Game.asBoth (G : Game m) (O : ∀ q, G.Answer q) := G.both (fun p => O (.oracle p)) fun n x => O (.adversary n x)

variable {G : Game m} [∀ n, Coded (G.Input n)]

theorem inRounds_asBoth (q : Point ⊕ Σ n, G.Input n) {S : ℕ} (short : (enc q).size ≤ S) :
    InRounds 1 1 (fun q : G.Call => q.length ≤ S) (G.asBoth · q) := by
  rcases q with p | p <;>
    have fits : p.1 ≤ S := (length_le_size p).trans (le_trans ((Nat.le_add_left ..).trans (Nat.le_succ _)) short)
  · exact (InRounds.call (R := G.Answer) (allowed := (·.length ≤ S)) (.oracle p) fits).map fun y =>
      Sum.inl (⟨m p.1, y⟩ : Point)
  · exact (InRounds.call (R := G.Answer) (allowed := (·.length ≤ S)) (.adversary p.1 p.2) fits).map fun y =>
      Sum.inr (Sigma.mk p.1 y)

variable [∀ n, Coded (G.Output n)]

theorem Machine.exists_reduction (hm : PolyBounded m) (M : Machine G) :
    ∃ R : Reduction G (pseudorandomness m), R.IsPolynomial ∧ R.advantage = M.advantage := by
  obtain ⟨rounds, -, -, c, short⟩ := M.algorithm_polyTime
  let input (x : Σ k, Str (M.coins k) × Str (m k)) : ℕ × Point × Point := (x.1, ⟨_, x.2.1⟩, ⟨_, x.2.2⟩)
  have k : PTime (fun x : Σ k, Str (M.coins k) × Str (m k) => enc x.1) fun x => x.1 := PTree.self
  have size : PSize (fun x => enc x.1) input := k.size.pair
    (.pair (psize_point (pbound_comp (polyBounded_of_polyTime M.coins_polyTime) k.pbound))
      (psize_point (pbound_comp hm k.pbound)))
  obtain ⟨S, hS, le⟩ := exists_polyBounded ((rounds.ptime.pbound.pull_of_size input size).add ((size.add (.const 1)).pow c))
  simp only [codeLength_eq] at short
  obtain ⟨R, polynomial, same⟩ := PRFDepth.exists_reduction (G := G) (H := pseudorandomness m)
    (fun k => unif (Str (M.coins k))) (fun k coins y O => M.algorithm.run (G.asBoth O) (input ⟨k, coins, y⟩)) hS
    fun k coins y => (inRounds_run _ _ G.asBoth fun l hl => inRounds_asBoth _
      ((short _ l hl).trans (le_of_add_le_right (le ⟨k, coins, y⟩)))).of_le (le_of_add_le_left (le ⟨k, coins, y⟩))
  exact ⟨R, polynomial, by funext f A k; exact same f A k⟩

/-- A function that takes polynomial time is determined by the description of its machine. -/
instance {X Y : Type} [Coded X] [Coded Y] : Countable {F : X → Y // PolyTime F} := by
  choose M c computes using fun F : {F : X → Y // PolyTime F} => F.2
  choose d describes using fun F => (M F).exists_description
  refine Function.Injective.countable (f := d) fun F F' same => Subtype.ext (funext fun x => encode_injective ?_)
  have machine : M F = M F' := by rw [← describes F [], same, describes]
  exact (computes F x).unique (machine ▸ computes F' x)

instance : Countable (Machine G) := by
  refine Function.Injective.countable (f := fun M : Machine G =>
    (Subtype.mk (p := PolyTime) _ M.coins_polyTime, Subtype.mk (p := PolyTime) _ M.algorithm_polyTime.rounds,
      Subtype.mk (p := PolyTime) _ M.algorithm_polyTime.query, Subtype.mk (p := PolyTime) _ M.algorithm_polyTime.output)) ?_
  rintro ⟨coins, ⟨rounds, query, output⟩, _, _⟩ ⟨_, ⟨_, query', output'⟩, _, _⟩ same
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at same
  obtain ⟨rfl, rfl, queries, outputs⟩ := same
  obtain rfl : query = query' := congrArg Function.curry queries
  obtain rfl : output = output' := congrArg Function.curry outputs
  rfl

theorem exists_list_of_machines (G : Game m) [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] (hm : PolyBounded m) :
    ∃ R : ℕ → Reduction G (pseudorandomness m), (∀ i, (R i).IsPolynomial) ∧
      ∀ M : Machine G, ∃ i, (R i).advantage = M.advantage := by
  choose R polynomial same using Machine.exists_reduction (G := G) hm
  obtain ⟨idle, few, -⟩ := exists_reduction (G := G) (H := pseudorandomness m) (fun _ => Law.pure ()) (fun _ _ _ _ => false)
    (.const 0) fun _ _ _ => .const _
  obtain ⟨list, onto⟩ := exists_surjective_nat (Option (Machine G))
  refine ⟨fun i => (list i).elim idle R, fun i => ?_, fun M => (onto (some M)).imp fun i hi => by simp [hi, same]⟩
  cases h : list i <;> simp [h, few, polynomial]

theorem Game.ReducesInPolyTime.reducesTo {c : ℕ} (h : G.ReducesInPolyTime c) (hm : PolyBounded m) :
    G.ReducesTo c (pseudorandomness m) := by
  obtain ⟨M, wins⟩ := h
  obtain ⟨R, polynomial, same⟩ := M.exists_reduction hm
  exact ⟨R, polynomial, by rwa [← same] at wins⟩

theorem Game.Defeats.machines {c : ℕ} (h : G.Defeats c (pseudorandomness m)) (hm : PolyBounded m) : G.DefeatsMachines c := by
  obtain ⟨R, polynomial, complete⟩ := exists_list_of_machines G hm
  obtain ⟨f, A, breaks, useless⟩ := h R polynomial
  exact ⟨f, A, breaks, fun M => (complete M).elim fun i same => same ▸ not_not.1 (useless i)⟩

end PRFDepth
