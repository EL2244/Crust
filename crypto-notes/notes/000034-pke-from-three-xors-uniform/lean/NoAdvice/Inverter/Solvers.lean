import NoAdvice.Inverter.Score
import NoAdvice.Method.FairBits

/-! # From a solver to an attack

A *solver* is an attack on a random local function in the working language: it draws coins from any convenient set and
indexes the outputs that it reads as it likes. Here it becomes an `Attack`, which has only fair bits, reads the first
rows of the hypergraph, and takes its time bound from the number of its coins. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Classical

/-- The tuples from which the hypergraph is drawn. -/
abbrev Edges (distinct : Bool) (n k : ℕ) : Type := {S : Fin k → Fin n // distinct → ∀ i j, S i = S j → i = j}

theorem isEdges_val (distinct : Bool) (n k : ℕ) : IsEdges (Subtype.val : Edges distinct n k → _) :=
  ⟨Subtype.val_injective, fun S inj => ⟨⟨S, fun _ _ _ h => inj h⟩, rfl⟩⟩

instance (distinct : Bool) (u k : ℕ) : Nonempty (Edges distinct (2 ^ (u + k)) k) :=
  have le : k ≤ 2 ^ (u + k) := (Nat.le_add_left ..).trans Nat.lt_two_pow_self.le
  ⟨Fin.castLE le, fun _ _ _ h => Fin.castLE_injective le h⟩

/-- What an attacker sees: m tuples of k positions, and a bit for each. -/
abbrev Outputs (n m k : ℕ) : Type := (Fin m → Fin k → Fin n) × V m

/-- The probability that the answer of A to m noisy outputs, under a key x of 2^(u + k) bits, satisfies `wins`. The
noisy predicate P reads k key bits and a hidden die. -/
def success {k m T : ℕ} {D : Type} [Finite D] [Nonempty D] (P : V k → D → F2) (distinct : Bool) (u : ℕ)
    (A : V T × Outputs (2 ^ (u + k)) m k → Word) (wins : Word → V (2 ^ (u + k)) → Prop) : ℝ :=
  (unif (V T × (Fin m → Edges distinct (2 ^ (u + k)) k) × V (2 ^ (u + k)) × (Fin m → D))).pr fun ω =>
    wins (A (ω.1, fun i => (ω.2.1 i).1, fun i => P (fun j => ω.2.2.1 ((ω.2.1 i).1 j)) (ω.2.2.2 i))) ω.2.2.1

/-- An attack on keys of 2^(u + k) bits that is given u and a time bound. -/
structure Solver (k : ℕ) : Type 1 where
  (I Ξ : ℕ × ℕ → Type)
  [codedI : ∀ p, Coded (I p)]
  [finiteI : ∀ p, Finite (I p)]
  [coded : ∀ p, Coded (Ξ p)]
  [finite : ∀ p, Finite (Ξ p)]
  [nonempty : ∀ p, Nonempty (Ξ p)]
  run : ∀ p, Ξ p × (I p → (Fin k → Fin (2 ^ (p.1 + k))) × F2) → Word
  listed : Listed runCode I
  coins : Coins runCode Ξ
  time : PTime (ext runCode fun p => Ξ p × (I p → (Fin k → Fin (2 ^ (p.1 + k))) × F2)) fun q => run q.1 q.2
attribute [instance] Solver.codedI Solver.finiteI Solver.coded Solver.finite Solver.nonempty

variable {k : ℕ} (S : Solver k)

/-- The probability that the answer of the solver satisfies `wins`. -/
def Solver.success {T : Type} [Finite T] [Nonempty T] (P : V k → T → F2) (distinct : Bool) (p : ℕ × ℕ)
    (wins : Word → V (2 ^ (p.1 + k)) → Prop) : ℝ :=
  (unif (S.Ξ p × V (2 ^ (p.1 + k)) × (S.I p → Edges distinct (2 ^ (p.1 + k)) k × T))).pr fun ω =>
    wins (S.run p (ω.1, fun i => output P Subtype.val ω.2.1 (ω.2.2 i))) ω.2.1

/-- With the error ε, the solver finds the key, and that key has many zeros and many ones. -/
def Solver.FindsKey {T : Type} [Finite T] [Nonempty T] (P : V k → T → F2) (distinct : Bool) (d : ℕ) (p : ℕ × ℕ)
    (ε : ℝ) : Prop :=
  1 - ε ≤ S.success P distinct p fun w x => Mixed (2 * 2 ^ (p.1 / d)) x ∧ Equivalent P (readBits _ w) x

/-- With the error ε, the solver accepts the outputs of P and rejects bits that come from Q. -/
def Solver.Distinguishes {T T' : Type} [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] (P : V k → T → F2)
    (Q : T' → F2) (distinct : Bool) (p : ℕ × ℕ) (ε : ℝ) : Prop :=
  (1 - ε ≤ S.success P distinct p fun w _ => w = [true]) ∧
    (S.success (fun _ => Q) distinct p fun w _ => w = [true]) ≤ ε

/-- For every c, some solver reaches the goal with the error n^-c at infinitely many lengths n = 2^u, if it is allowed
the time `T u`. It reads O(n q^(2k + 5)) outputs, where q is about n^(1/d). -/
def Achievable (k d : ℕ) (T : ℕ → ℕ) (Goal : Solver k → ℕ × ℕ → ℝ → Prop) : Prop :=
  ∀ c, ∃ (S : Solver k) (K : ℕ), ∀ u₀, ∃ u ≥ u₀,
    ∀ B ≥ T u, Nat.card (S.I (u, B)) ≤ K * (2 ^ u * (2 ^ (u / d)) ^ (2 * k + 5)) ∧ Goal S (u, B) (1 / 2 ^ (c * u))

theorem ptime_runRoot (d : ℕ) : PTime runCode fun p => 2 ^ (p.1 / d) :=
  .powNat (.const 2) (ptime_runLog.divNat (.const d)) (ptime_runLength.pbound.two_pow_of_le fun _ => Nat.div_le_self ..)

theorem ptime_runKey (k : ℕ) : PTime runCode fun p => 2 ^ (p.1 + k) :=
  (ptime_runLength.mulNat (.const (2 ^ k))).congr fun _ => pow_add ..

/-- **An algorithm imitates the solver,** up to the error n^-c, if it has enough coins. -/
theorem Solver.exists_attack (m : ℕ → ℕ) (c : ℕ) : ∃ (A : Attack fun v => Outputs (2 ^ v) (m (2 ^ v)) k) (c' : ℕ),
    ∀ u B₀ T, (B₀ + 2 ^ (u + k)) ^ c' ≤ T → 0 < u → ∃ B ≥ B₀,
      ∀ {D : Type} [Finite D] [Nonempty D] (P : V k → D → F2) distinct wins, Nat.card (S.I (u, B)) ≤ m (2 ^ (u + k)) →
        S.success P distinct (u, B) wins - 1 / 2 ^ (c * u) ≤ NoAdvice.success P distinct u (A.run (u + k, T)) wins := by
  obtain ⟨c', draw, hdraw, fair⟩ := S.coins.exists_from_word (ptime_runLength.two_pow_mul c)
  obtain ⟨row, hrow⟩ :=
    S.listed.exists_embedding (κ := fun p => Fin (Nat.card (S.I p))) (.fin (.natCard S.listed)) (by simp)
  -- All the arguments on which the algorithm has to behave: u, the number of coins, the coins and the outputs.
  let Args := {x : Σ s : ℕ × ℕ, V s.2 × Outputs (2 ^ (s.1 + k)) (m (2 ^ (s.1 + k))) k //
    Nat.card (S.I (x.1.1, Nat.nthRoot c' x.1.2)) ≤ m (2 ^ (x.1.1 + k))}
  let e (x : Args) : Unif.Tree := .node (runCode (x.1.1.1 + k, x.1.1.2)) (enc x.1.2)
  let p (x : Args) : ℕ × ℕ := (x.1.1.1, Nat.nthRoot c' x.1.1.2)
  have length : PTime e fun x => 2 ^ (x.1.1.1 + k) := PTree.self.fst.fst
  have size : PTime e fun x => 2 ^ x.1.1.1 := (length.divNat (.const (2 ^ k))).congr fun x => by
    rw [pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
  have hT : PTime e fun x => x.1.1.2 := PTree.self.fst.snd
  have coins : PTime e fun x => x.1.2.1 := PTree.self.snd.fst
  have graph : PTime e fun x => x.1.2.2.1 := PTree.self.snd.snd.fst
  have outputs : PTime e fun x => x.1.2.2.2 := PTree.self.snd.snd.snd
  have code : PTree e fun x => runCode (p x) := size.pair (hT.nthRoot _)
  have rows := (hrow.pull p code).unlam
  have listed := S.listed.pull p code
  have drawn := PTime.substAlong (f := draw) hdraw (fun x : Args => (x.1.1.1, x.1.1.2)) (size.pair hT) coins
  have index : PTime (ext e fun x => S.I (p x)) fun q => (row (p q.1) q.2).castLE q.1.2 := rows
  have shown : PTime e fun x i => (x.1.2.2.1 ((row (p x) i).castLE x.2), x.1.2.2.2 ((row (p x) i).castLE x.2)) :=
    .lam listed ((PTime.app _ _ graph.weaken index).pair (PTime.app _ _ outputs.weaken index))
  obtain ⟨run, time, runs⟩ := exists_total_word (PTime.substAlong (f := S.run) S.time p code (drawn.pair shown))
  refine ⟨⟨fun p x => run (.node (runCode p) (enc x)), time.call PTree.self⟩, c', fun u B₀ T enough pos => ?_⟩
  obtain ⟨large, -, close⟩ :=
    fair ((Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.pow_le_pow_right two_pos (Nat.le_add_right u k)) B₀) c').trans
      enough) pos
  refine ⟨_, large, fun {D} _ _ P distinct wins long => ?_⟩
  let pick (i : S.I (u, Nat.nthRoot c' T)) : Fin (m (2 ^ (u + k))) := (row _ i).castLE long
  have samples : (law fun ω : (Fin (m (2 ^ (u + k))) → Edges distinct (2 ^ (u + k)) k) × V (2 ^ (u + k)) ×
      (Fin (m (2 ^ (u + k))) → D) => (ω.2.1, fun i => (ω.1 (pick i), ω.2.2 (pick i)))) = unif _ :=
    (law_left_comm _).trans (law_pair_unif law_id fun _ =>
      (law_comp (law_pi_pair_unif fun _ => law_id) fun ω i => ω (pick i)).trans
        (law_restrict ((Fin.castLE_injective long).comp (row _).injective)))
  refine le_trans (sub_le_sub (pr_unif_prod _).le (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))
    ((close (fun ξ => (unif (V (2 ^ (u + k)) × (S.I _ → Edges distinct (2 ^ (u + k)) k × D))).pr
      fun ω => wins (S.run (u, _) (ξ, fun i => output P Subtype.val ω.1 (ω.2 i))) ω.1)
      fun _ => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩).trans_eq (Eq.symm ?_))
  refine (pr_unif_prod _).trans ?_
  rw [← samples]
  exact congrArg (unif (V T)).ex (funext fun y => congrArg (Law.pr (unif _)) (funext fun ω => congrArg (wins · ω.2.1)
    (runs ⟨⟨(u, T), y, fun i => (ω.1 i).1, fun i => P (fun j => ω.2.1 ((ω.1 i).1 j)) (ω.2.2 i)⟩, long⟩)))

end NoAdvice
