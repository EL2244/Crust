import WhiteBox.Separation.Insensitive

/-!
# Evaluating obfuscated programs (Section 8.3)

A *triple* `F = (f, Obf, Dec)` defines an oracle `Γ_F`, in which `Eval` decrypts a program and runs the circuit that it
finds. That circuit may evaluate programs in its turn, but only shorter ones.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-! ## A circuit as a query algorithm -/

/-- Evaluate a gate, and append its value to the wires. -/
def OracleGate.algorithm (wires : BitString) : OracleGate → QueryAlg (Query BitString) BitString BitString
  | nand i j => .ret (wires ++ [!(wires.getD i false && wires.getD j false)])
  | query q i => .ask (q.map (bitsAt wires)) fun r => .ret (wires ++ [r.getD i false])

def OracleCircuit.algorithm (C : OracleCircuit) (x : BitString) : QueryAlg (Query BitString) BitString BitString :=
  (C.gates.foldlM OracleGate.algorithm (bitsAt x (List.range C.inputs))).map (bitsAt · C.outputs)

@[simp] theorem OracleCircuit.run_algorithm (C : OracleCircuit) (x : BitString) (Γ : Separation.Answers) :
    (C.algorithm x).run Γ = C.run Γ x := by
  rw [algorithm, QueryAlg.run_map, run]
  generalize bitsAt x (List.range C.inputs) = wires
  induction C.gates generalizing wires with
  | nil => rfl
  | cons g gates ih => rw [List.foldlM_cons, QueryAlg.bind_eq, QueryAlg.run_bind, ih]; cases g <;> rfl

theorem OracleGate.costsAtMost (wires : BitString) :
    ∀ g : OracleGate, (g.algorithm wires).CostsAtMost Query.size (enc g).size
  | nand _ _ => trivial
  | query q i => by
    have same : (q.map (bitsAt wires)).size = q.size := by cases q <;> simp [Query.map, Query.size, bitsAt]
    refine ⟨same.trans_le (q.size_le_codeLength.trans ((codeLength_eq q).trans_le ?_)), fun _ => trivial⟩
    exact (Tree.size_fst_le (enc (q, i))).trans (Tree.size_snd_le (enc (query q i)))

/-- The queries of a circuit are no longer, all together, than its description. -/
theorem OracleCircuit.costsAtMost (C : OracleCircuit) (x : BitString) :
    (C.algorithm x).CostsAtMost Query.size (codeLength C) := by
  have cheap (gates : List OracleGate) (wires : BitString) :
      (gates.foldlM OracleGate.algorithm wires).CostsAtMost Query.size (enc gates).size := by
    induction gates generalizing wires with
    | nil => trivial
    | cons g gates ih => exact ((g.costsAtMost wires).bind fun _ => ih _).mono (Nat.le_succ _)
  rw [codeLength_eq]
  exact ((cheap ..).map _).mono ((Tree.size_fst_le (enc (C.gates, C.outputs))).trans (Tree.size_snd_le (enc C)))

section
variable {Q R Q' R' α : Type} {A : QueryAlg Q R α} {price : Q → ℕ} {n : ℕ}

theorem run_congr_of_costsAtMost (h : A.CostsAtMost price n) {O O' : Q → R} (same : ∀ q, price q ≤ n → O' q = O q) :
    A.run O' = A.run O :=
  QueryAlg.run_congr fun q hq => same q ((List.le_sum_of_mem (List.mem_map_of_mem hq)).trans (h.sum_le O))

theorem costsAtMost_subst_of_le {C : Q → QueryAlg Q' R' R} {cost : Q' → ℕ} {c : ℕ} (h : A.CostsAtMost price n)
    (hC : ∀ q, price q ≤ n → (C q).CostsAtMost cost (c * price q)) : (A.subst C).CostsAtMost cost (c * n) := by
  induction A generalizing n with
  | ret a => trivial
  | ask q k ih =>
    exact ((hC q h.1).bind fun r => ih r (h.2 r) fun q' le => hC q' (by omega)).mono
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' h.1])

end

theorem OracleCircuit.run_congr {C : OracleCircuit} {Γ Γ' : Separation.Answers}
    (same : ∀ q, q.size ≤ codeLength C → Γ' q = Γ q) : C.run Γ' = C.run Γ :=
  funext fun x => by simpa using run_congr_of_costsAtMost (C.costsAtMost x) same

namespace Separation

/-! ## The oracle of a triple -/

/-- A point of the triple `(f, Obf, Dec)`. -/
inductive Site
  | f (x : BitString)
  | obf (C r : BitString)
  | dec (h : BitString)
deriving DecidableEq

def Site.size : Site → ℕ
  | f x => x.length + 1
  | obf C r => C.length + r.length + 1
  | dec h => h.length + 1

/-- The empty string stands for `⊥`. -/
abbrev Triple : Type := Site → BitString

open Classical in
/-- Run the circuit with the description `d`, provided that there is one and that its length is at most `n`. -/
def evaluate (n : ℕ) (d x : BitString) : QueryAlg (Query BitString) BitString BitString :=
  if h : ∃ C : OracleCircuit, encode C = d ∧ codeLength C ≤ n then h.choose.algorithm x else .ret []

theorem evaluate_encode {n : ℕ} {C : OracleCircuit} (short : codeLength C ≤ n) (x : BitString) :
    evaluate n (encode C) x = C.algorithm x := by
  have h : ∃ C' : OracleCircuit, encode C' = encode C ∧ codeLength C' ≤ n := ⟨C, rfl, short⟩
  rw [evaluate, dite_eq_left h, encode_injective h.choose_spec.1]

theorem costsAtMost_evaluate (n : ℕ) (d x : BitString) : (evaluate n d x).CostsAtMost Query.size n := by
  unfold evaluate
  split_ifs with h
  exacts [(h.choose.costsAtMost x).mono h.choose_spec.2, trivial]

/-- A circuit's description lists its outputs, so the result is short. -/
theorem length_run_evaluate (n : ℕ) (d x : BitString) (Γ : Answers) : ((evaluate n d x).run Γ).length ≤ n := by
  have outputs (C : OracleCircuit) : (C.run Γ x).length ≤ codeLength C := by
    rw [OracleCircuit.run, bitsAt, List.length_map, codeLength_eq]
    exact (length_lt_size_enc _).le.trans ((Tree.size_snd_le (enc (C.gates, C.outputs))).trans (Tree.size_snd_le (enc C)))
  unfold evaluate
  split_ifs with h
  · rw [OracleCircuit.run_algorithm]
    exact (outputs _).trans h.choose_spec.2
  · exact n.zero_le

/-- How a query is answered from the triple. -/
def resolve : Query BitString → QueryAlg Site BitString BitString
  | .f x => .query (.f x)
  | .obf C r => .query (.obf C r)
  | .eval h x => .ask (.dec h) fun d => (evaluate h.length d x).subst fun q =>
    if q.size ≤ h.length then resolve q else .ret []
termination_by q => q.size
decreasing_by exact Nat.lt_succ_of_le (le_trans (by assumption) (Nat.le_add_right ..))

/-- The oracle `Γ_F`. -/
def answersOf (F : Triple) : Answers := fun q => (resolve q).run F

/-- One level of the recursion, with the inner queries answered by `Γ`. -/
def answerWith (F : Triple) (Γ : Answers) : Answers
  | .f x => F (.f x)
  | .obf C r => F (.obf C r)
  | .eval h x => (evaluate h.length (F (.dec h)) x).run Γ

variable {F F' : Triple} {n : ℕ} {q : Query BitString}

theorem answersOf_eq (F : Triple) (q : Query BitString) : answersOf F q = answerWith F (answersOf F) q := by
  cases q <;> rw [answersOf, resolve]
  · rfl
  · rfl
  rw [QueryAlg.run_ask, QueryAlg.run_subst]
  exact run_congr_of_costsAtMost (costsAtMost_evaluate ..) fun q small => by rw [ite_eq_left small]; rfl

@[simp] theorem answersOf_f (x : BitString) : answersOf F (.f x) = F (.f x) := answersOf_eq ..

@[simp] theorem answersOf_obf (C r : BitString) : answersOf F (.obf C r) = F (.obf C r) := answersOf_eq ..

/-- The recursion has only one solution. -/
theorem answersOf_unique {Γ : Answers} (solves : ∀ q, q.size ≤ n → answerWith F Γ q = Γ q) (small : q.size ≤ n) :
    answersOf F q = Γ q := by
  induction n generalizing q with
  | zero => exact absurd q.size_pos (by omega)
  | succ n ih =>
    rw [answersOf_eq, ← solves q small]
    rcases q with _ | _ | ⟨h, x⟩
    · rfl
    · rfl
    exact run_congr_of_costsAtMost (costsAtMost_evaluate ..) fun q inner =>
      ih (fun q hq => solves q (by omega)) (by simp only [Query.size] at small; omega)

/-- Small queries read only small sites. -/
theorem answersOf_congr (same : ∀ s, s.size ≤ n → F' s = F s) (small : q.size ≤ n) : answersOf F' q = answersOf F q := by
  refine answersOf_unique (fun q small => ?_) small
  rw [answersOf_eq F q]
  rcases q with x | ⟨C, r⟩ | ⟨h, x⟩
  · exact same (.f x) small
  · exact same (.obf C r) small
  · rw [answerWith, answerWith, same (.dec h) (by simp only [Query.size, Site.size] at small ⊢; omega)]

/-- **The oracle does not show which of two equivalent circuits a program decrypts to.** -/
theorem answersOf_update {h : BitString} {C C' : OracleCircuit} (short : codeLength C ≤ h.length)
    (short' : codeLength C' ≤ h.length) (equivalent : C'.run (answersOf F) = C.run (answersOf F)) :
    answersOf (Function.update F (.dec h) (encode C')) = answersOf (Function.update F (.dec h) (encode C)) := by
  have unaffected {D : OracleCircuit} (short : codeLength D ≤ h.length) :
      D.run (answersOf (Function.update F (.dec h) (encode C))) = D.run (answersOf F) :=
    OracleCircuit.run_congr fun q small => answersOf_congr (n := h.length)
      (fun s hs => Function.update_of_ne (by rintro rfl; exact Nat.not_succ_le_self _ hs) ..) (small.trans short)
  refine funext fun q => answersOf_unique (fun q _ => ?_) le_rfl
  rw [answersOf_eq _ q]
  rcases q with x | ⟨C, r⟩ | ⟨h', x⟩
  · simp [answerWith]
  · simp [answerWith]
  by_cases same : h' = h
  · simp [answerWith, same, evaluate_encode short, evaluate_encode short', unaffected short, unaffected short', equivalent]
  · simp [answerWith, same]

/-! ## A query reads few sites -/

/-- A query of size `s` reads at most `s` sites, nested calls included, and none of them is larger than `s`. -/
theorem costsAtMost_resolve {cost : Site → ℕ} {c : ℕ} (cheap : ∀ s, s.size ≤ n → cost s ≤ c) (small : q.size ≤ n) :
    (resolve q).CostsAtMost cost (c * q.size) := by
  induction n generalizing q with
  | zero => exact absurd q.size_pos (by omega)
  | succ n ih =>
    have one : c ≤ c * q.size := Nat.le_mul_of_pos_right _ q.size_pos
    rcases q with x | ⟨C, r⟩ | ⟨h, x⟩ <;> rw [resolve]
    · exact QueryAlg.costsAtMost_query.2 ((cheap (.f x) small).trans one)
    · exact QueryAlg.costsAtMost_query.2 ((cheap (.obf C r) small).trans one)
    simp only [Query.size] at small
    have first := cheap (.dec h) (by simp only [Site.size]; omega)
    refine ⟨first.trans one, fun d => (costsAtMost_subst_of_le (c := c) (costsAtMost_evaluate ..) fun q inner => ?_).mono ?_⟩
    · rw [ite_eq_left inner]
      exact ih (fun s hs => cheap s (by omega)) (by omega)
    · simp only [Query.size, Nat.mul_add]
      omega

/-- **Lemma 8.5, for queries to `Γ`.** So an insensitive experiment hardly notices a random change of the triple. -/
theorem Insensitive.ex_le {α Ω : Type} {m : Answers → Law α} {K : ℕ} (h : Insensitive m K) (F : Triple) (ν : Law Ω)
    (F' : Ω → Triple) {p : ℝ} (rare : ∀ s, ν.pr (F' · s ≠ F s) ≤ p) (score : Ω → α → ℝ) (bounded : ∀ ω a, |score ω a| ≤ 1) :
    (ν.ex fun ω => (m (answersOf (F' ω))).ex (score ω)) ≤ (ν.ex fun ω => (m (answersOf F)).ex (score ω)) + 2 * (K * p) := by
  have nonneg : 0 ≤ p := (ν.pr_nonneg _).trans (rare (.f []))
  have answers (q : Query BitString) : (ν.pr fun ω => answersOf (F' ω) q ≠ answersOf F q) ≤ q.size * p := by
    have few := costsAtMost_resolve (cost := fun _ => 1) (q := q) (fun _ _ => le_rfl) le_rfl
    refine le_trans (ν.pr_mono fun ω changed => ?_)
      ((pr_asks_changed_le (ν := ν.map F') (Γ := F) few nonneg fun s => by simpa using rare s).trans_eq (by rw [one_mul]))
    by_contra! same
    exact changed (QueryAlg.run_congr same)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h _ (ν.map fun ω => answersOf (F' ω)) p nonneg answers) zero_le_two))
  rw [Law.ex_map, ← Law.ex_const_mul, ← Law.ex_add]
  refine ν.ex_mono fun ω => ?_
  have near := (close_statDist (m (answersOf F)) (m (answersOf (F' ω)))).abs_ex_sub_le_mul
    (fun a => (abs_le.1 (bounded ω a)).1) fun a => (abs_le.1 (bounded ω a)).2
  linarith [(abs_le.1 near).1]

end Separation
end WhiteBox
