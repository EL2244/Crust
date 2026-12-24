import NikeParties.Oracle.World

/-!
# Query algorithms that a machine can run

Eve has to run algorithms on the true table, where she takes note of what they read, and also on tables that she only
imagines. `Runs H A` says that a machine with the oracle `H` can run `A` on any table that it has access to, and list
the queries.
-/

noncomputable section

namespace NikeParties

open Complexity
open Cryptography.QueryAlg

variable {α β X X' Y Z : Type} [Coded X] [Coded X'] [Coded Y] [Coded Z] {T : Table} {O H : Oracle} {b m : ℕ}

/-! ## Short queries -/

/-- Every query of `A` has at most `b` bits. -/
def AsksShort (A : Alg α) (b : ℕ) : Prop := ∀ answer, ∀ q ∈ A.asked answer, codeLength q ≤ b

namespace AsksShort

variable {A : Alg α}

theorem mono {b' : ℕ} (h : AsksShort A b) (le : b ≤ b') : AsksShort A b' := fun _ q hq => (h _ q hq).trans le

protected theorem bind {B : α → Alg β} (hA : AsksShort A b) (hB : ∀ a, AsksShort (B a) b) : AsksShort (A.bind B) b :=
  fun answer => asked_bind (O := answer) A B ▸ List.forall_mem_append.2 ⟨hA _, hB _ _⟩

protected theorem map (h : AsksShort A b) (g : α → β) : AsksShort (A.map g) b := h.bind fun _ _ => nofun

protected theorem each {A : Fin m → Alg α} (h : ∀ i, AsksShort (A i) b) : AsksShort (each A) b := by
  induction m with
  | zero => exact fun _ => nofun
  | succ m ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).map _

end AsksShort

/-! ## Questions to the whole oracle -/

/-- A question to the oracle costs at most one query to the ideal key exchange. -/
def consult (H : Oracle) (w : Word) : Alg Bool :=
  let p := decode (Query × ℕ) w.tail
  if false :: encode p = w then (query p.1).map fun a => (encode a).getD p.2 false else ret (w.headD false && H w.tail)

theorem run_consult (w : Word) : (consult H w).run T.answer = world T H w := by
  obtain _ | ⟨_ | _, w⟩ := w <;> simp [consult, world, Oracle.join, bitsOf_eq, apply_ite (run T.answer)]

theorem atMost_consult (H : Oracle) (w : Word) : (consult H w).AtMost 1 := by
  fun_cases consult H w
  exacts [(atMost_query _).map _, atMost_ret _]

/-- The query that a question leads to, if any. -/
def queriesOf (w : Word) : List Query :=
  if false :: encode (decode (Query × ℕ) w.tail) = w then [(decode (Query × ℕ) w.tail).1] else []

theorem asked_consult (answer : Query → Word) (w : Word) : (consult H w).asked answer = queriesOf w := by
  simp [consult, queriesOf, apply_ite (asked answer)]

/-- Ask some questions, of which each depends on the earlier answers. -/
def questions (H : Oracle) (next : List Bool → Word) : ℕ → Alg (List Bool)
  | 0 => ret []
  | j + 1 => (questions H next j).bind fun l => (consult H (next l)).map (l ++ [·])

variable {next : List Bool → Word}

theorem atMost_questions (H : Oracle) (next : List Bool → Word) : ∀ j, (questions H next j).AtMost j
  | 0 => atMost_ret _
  | j + 1 => (atMost_questions H next j).bind fun _ => (atMost_consult ..).map _

theorem run_questions_succ (j : ℕ) : (questions H next (j + 1)).run T.answer =
    (questions H next j).run T.answer ++ [world T H (next ((questions H next j).run T.answer))] := by
  rw [questions, run_bind, run_map, run_consult]

theorem length_run_questions (j : ℕ) : ((questions H next j).run T.answer).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [run_questions_succ, ih]

theorem asked_questions (j : ℕ) : (questions H next j).asked T.answer =
    (List.range j).flatMap fun i => queriesOf (next (((questions H next j).run T.answer).take i)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run_questions_succ, questions, asked_bind, asked_map, asked_consult, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.take_left' (length_run_questions j)]
    refine congrArg (· ++ _) (List.flatMap_congr fun i hi => ?_)
    rw [List.take_append_of_le_length ((List.mem_range.1 hi).le.trans (length_run_questions j).ge)]

/-- The questions to `H` may have any length. -/
theorem asksShort_questions (short : ∀ l w, next l = false :: w → w.length ≤ b) : ∀ j, AsksShort (questions H next j) b
  | 0 => fun _ => nofun
  | j + 1 => (asksShort_questions short j).bind fun l => .map (fun answer q hq => by
      rw [asked_consult, queriesOf, List.mem_ite_nil_right, List.mem_singleton] at hq
      obtain ⟨eq, rfl⟩ := hq
      exact le_of_add_le_left (le_of_add_le_left ((codeLength_pair _ _).ge.trans (short l _ eq.symm)))) _

/-! ## Running -/

/-- Given `x` and the oracle `H`, a machine can run `A x` on any table `T s` that it can compute, and list the
queries. -/
def Runs (H : Oracle) (A : X → Alg Y) : Prop :=
  ∀ ⦃S : Type⦄ [Coded S] ⦃O : Oracle⦄ (T : S → Table), (O.Computes fun p : S × Query => (T p.1).answer p.2) →
    O.Computes H → O.Computes fun p : S × X => ((A p.2).run (T p.1).answer, (A p.2).asked (T p.1).answer)

namespace Runs

variable {A : X → Alg Y}

protected theorem ret (g : X → Y) (hg : PolyTime g := by polytime) : Runs H fun x => ret (g x) :=
  fun S _ _ _ _ _ => .of_ptime fun p : S × X => (g p.2, ([] : List Query))

theorem pull (h : Runs H A) (g : X' → X) (hg : PolyTime g := by polytime) : Runs H fun x => A (g x) :=
  fun S _ _ T hT hH => (h T hT hH).pull fun p : S × X' => (p.1, g p.2)

protected theorem bind {B : X × Y → Alg Z} (hA : Runs H A) (hB : Runs H B) :
    Runs H fun x => (A x).bind fun y => B (x, y) := fun S _ _ T hT hH =>
  ((hA T hT hH).bind (((hB T hT hH).pull fun p : (S × X) × Y × List Query => (p.1.1, p.1.2, p.2.1)).map
    fun p out => (out.1, p.2.2 ++ out.2))).congr fun _ => by simp

protected theorem map (h : Runs H A) (g : X → Y → Z) (hg : PolyTime fun p : X × Y => g p.1 p.2 := by polytime) :
    Runs H fun x => (A x).map (g x) := h.bind (.ret _ hg)

protected theorem each {A : Fin m → X → Alg Y} (h : ∀ i, Runs H (A i)) : Runs H fun x => each (A · x) := by
  induction m with
  | zero => exact .ret _ (PTime.const _).polyTime
  | succ m ih =>
    exact (h 0).bind (((ih fun i => h i.succ).pull fun p : X × Y => p.1).map
      fun p rest => (Fin.cons p.2 rest : Fin (m + 1) → Y))

protected theorem questions (next : X → List Bool → Word) (j : X → ℕ)
    (hnext : PolyTime fun p : X × List Bool => next p.1 p.2 := by polytime) (hj : PolyTime j := by polytime) :
    Runs H fun x => questions H (next x) (j x) := by
  intro S _ O T hT hH
  have step := ((hT.worlds hH).pull fun p : (S × X) × List Bool => (p.1.1, next p.1.2 p.2)).map fun p a => p.2 ++ [a]
  have rounds : PTime enc fun p : S × X => j p.2 := by polytime
  have answers : O.Computes fun p : S × X => (questions H (next p.2) (j p.2)).run (T p.1).answer :=
    OTime.recurrence_of_small (O := fun _ => O)
      (σ := fun (p : S × X) i => (questions H (next p.2) i).run (T p.1).answer)
      (fun p _ l => l ++ [world (T p.1) H (next p.2 l)]) (fun _ i _ => run_questions_succ i) rounds PTime.nil
      (OTime.pull step (fun p : Σ _ : Σ _ : S × X, ℕ, List Bool => (p.1.1, p.2))
        (PTree.self.fst.fst.node PTree.self.snd))
      (((PBound.const 4).mul rounds.pbound).add (.const 1))
      fun p i le => (Tree.size_ofBits_le _).trans (by rw [length_run_questions]; omega)
  exact (answers.map fun p l => (l, (List.range (j p.2)).flatMap fun i => queriesOf (next p.2 (l.take i)))).congr
    fun p => by rw [asked_questions]

protected theorem execute (P : X → OracleProtocol m) (setup : Runs H fun p : X × Word => (P p.1).setup p.2)
    (gen : ∀ i, Runs H fun p : X × Word × Word => (P p.1).gen i p.2.1 p.2.2)
    (derive : ∀ i, Runs H fun p : X × Word × Transcript m => (P p.1).derive i p.2.1 p.2.2) :
    Runs H fun p : X × Word × (Fin m → Word) => execute (P p.1) p.2 := by
  have setup := setup.pull fun p : X × Word × (Fin m → Word) => (p.1, p.2.1)
  have gen := Runs.each fun i => (gen i).pull fun p : (X × Word × (Fin m → Word)) × Word => (p.1.1, p.2, p.1.2.2 i)
  have derive := Runs.each fun i => (derive i).pull
    fun p : ((X × Word × (Fin m → Word)) × Word) × (Fin m → Word × Word) =>
      (p.1.1.1, (p.2 i).2, p.1.2, fun j => (p.2 j).1)
  have all := setup.bind (gen.bind (derive.map fun p lists => ((p.1.2, fun j => (p.2 j).1), lists)))
  exact all

end Runs

/-! ## Taking note of what is read -/

/-- The points that some queries read, with their values. -/
def pointsRead (T : Table) (queries : List Query) : View := queries.flatMap fun q => q.lookUp.trace T

theorem run_record_eq (A : Alg α) : (record A).run T.answer = pointsRead T (A.asked T.answer) := by
  simp only [run_record, trace, byPoints, asked_subst, Query.run_lookUp, pointsRead, List.map_flatMap]

theorem computes_pointsRead {S : Type} [Coded S] {T : S → Table}
    (hT : O.Computes fun p : S × Query => (T p.1).answer p.2) :
    O.Computes fun p : S × List Query => pointsRead (T p.1) p.2 := by
  have one : O.Computes fun p : S × Query => p.2.lookUp.trace (T p.1) :=
    (((hT.pull fun p : S × Query => (p.1, .pub p.2.privateKey)).pair hT).map fun p w =>
      (Point.g p.2.privateKey, w.1) :: p.2.fields.2.elim [] fun Y => [(Point.f (insert w.1 Y), w.2)]).congr
        (by rintro ⟨s, _ | _⟩ <;> rfl)
  have all : O.Computes fun p : S × List Query => p.2.map fun q => q.lookUp.trace (T p.1) :=
    OTime.map PTime.self.snd
      (OTime.pull one (fun p : Σ _ : S × List Query, Query => (p.1.1, p.2)) (PTree.self.fst.fst.node PTree.self.snd))
  exact all.map fun _ l => l.flatten

/-- A loop that adds a short piece to a list for each member of another. -/
theorem Oracle.Computes.foldl_append [Inhabited Z] {g : X → List Y → Z → List Y}
    (h : O.Computes fun p : X × List Y × Z => g p.1 p.2.1 p.2.2) {b : X → ℕ} (hb : PBound enc b)
    (small : ∀ x l z, (enc (g x l z)).size ≤ b x) :
    O.Computes fun p : X × List Z => p.2.foldl (fun l z => l ++ g p.1 l z) [] := by
  have size (x : X) (zs : List Z) : (enc (zs.foldl (fun l z => l ++ g x l z) [])).size ≤ zs.length * b x + 1 := by
    induction zs using List.reverseRecOn with
    | nil => exact Nat.le_add_left ..
    | append_singleton zs z ih =>
      rw [List.foldl_concat, List.length_append, List.length_singleton]
      generalize zs.foldl _ _ = l at ih
      linarith [size_enc_append l (g x l z), small x l z]
  have step := (h.pull fun p : ((X × List Z) × ℕ) × List Y => (p.1.1.1, p.2, p.1.1.2.getD p.1.2 default)).map
    fun p new => p.2 ++ new
  refine (OTime.recurrence_of_small (e := enc) (O := fun _ => O)
    (σ := fun (p : X × List Z) i => (p.2.take i).foldl (fun l z => l ++ g p.1 l z) [])
    (fun p i l => l ++ g p.1 l (p.2.getD i default)) (fun p i lt => ?_) PTime.self.snd.length PTime.nil
    (OTime.pull step (fun p : Σ _ : Σ _ : X × List Z, ℕ, List Y => ((p.1.1, p.1.2), p.2)) .self)
    ((PTime.self.snd.length.pbound.mul (hb.pull Prod.fst PTree.self.fst)).add (.const 1))
    fun p i _ => (size ..).trans ?_).congr fun p => by simp
  · rw [List.take_succ_eq_append_getElem lt, List.foldl_concat, List.getD_eq_getElem _ _ lt]
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (List.length_take_le' ..))

end NikeParties
