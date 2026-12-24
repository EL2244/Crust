import EKEM.Machine.Attacker.Lines

/-! # The attacker's queries inside the reduction -/

noncomputable section
namespace EKEM.Machine.Cage
open Matrix Shared.Quantum Function Classical
open Complexity (F2 Bits Idx bit len)

variable {A : Program Query} {X α σ κ Array Qubit : Type} [Bits α] [Bits σ] [Fintype Qubit] [DecidableEq Qubit]
  {cost : ℕ} (L : Cage A α σ κ cost Array Qubit) {h : Host X α σ κ} {l : A.Line}

/-- The line `l` behaves as a classical query. -/
structure IsQuery (A : Program Query) (l : A.Line) (kind : Option Query)
  (question answer : Register A.Array) : Prop where
  after : ∀ m, A.after l m = A.next l
  effect : ∀ input y m, (A.instr l).effect input y m = answer.write y m
  caught : ∀ W Z target input t m s φ, A.caughtFrom W Z target input (t + 1) (some l) m s φ =
    (if target s kind (question.read m) then normSq φ else 0) +
      if Z s kind (question.read m) then 0 else (W.response s kind (question.read m)).elim 0 fun y =>
        A.caughtFrom W Z target input t (A.next l) (answer.write y m) (s.next kind (question.read m)) φ

theorem classical_query (answers : h.Answers cost) {kind question answer} (query : IsQuery A l kind question answer)
    (ha : question.length ≤ maxQuery) (hb : answer.length ≤ maxQuery) : HasChart cost (L.Simulates h l cost) := by
  obtain ⟨t, le, computes⟩ := answers.classical kind _ ha _ hb
  let dst : Unit ⊕ Unit ⊕ Idx σ ⊕ (Σ _ : Fin answer.length, Unit) → Cell Array :=
    Sum.elim (fun _ => L.hit) <| Sum.elim (fun _ => L.stop) <| Sum.elim L.state fun j =>
      L.cell (answer.array, answer.start + j.1)
  let src : (Idx α ⊕ Idx σ) ⊕ (Σ _ : Fin question.length, Unit) → Cell Array :=
    Sum.elim (Sum.elim L.arg L.state) fun j => L.cell (question.array, question.start + j.1)
  let scratch : ℕ ↪ Array := .trans ⟨.scratch, fun _ _ => Part.scratch.inj⟩ L.own
  have inj : dst.Injective := by
    rintro (_ | _ | i | ⟨i, _⟩) (_ | _ | j | ⟨j, _⟩) <;> simp [dst, Fin.val_inj]
  have hsrc : ∀ j, src j ∉ cells scratch := by
    rintro ((j | j) | j)
    · exact fun ⟨_, eq⟩ => L.arg_apart j ⟨_, eq⟩
    all_goals simp [src, cells, scratch]
  have hdst : ∀ j, dst j ∉ cells scratch := by rintro (_ | _ | _ | _) <;> simp [dst, cells, scratch]
  obtain ⟨act, block, run⟩ := Computes.block (Qubit := Qubit) computes scratch src dst L.place inj hsrc hdst
    fun k _ => L.place_apart k _
  replace block := block.mono (t := cost - 1) (by rw [maxQuery_def] at ha hb; simp; omega) le_rfl
  have sub : cells scratch ∪ Set.range dst ⊆ cells L.own := by
    rintro _ (⟨_, eq⟩ | ⟨_ | _ | _ | _, rfl⟩)
    exacts [⟨_, eq⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  have written {M M'} (ch : Changes (cells scratch ∪ Set.range dst) M M') (y : ℕ → Bool)
      (hy : ∀ j < answer.length, M' (L.cell (answer.array, answer.start + j)) = y j) :
      L.view M' = answer.write y (L.view M) := funext fun c => by
    rw [Register.write]
    split_ifs with inside
    · rw [← hy _ (by omega), ← inside.1, Nat.add_sub_cancel' inside.2.1]
      rfl
    · refine ch _ ?_
      rintro (⟨_, eq⟩ | ⟨_ | _ | _ | ⟨j, _⟩, eq⟩) <;> simp [dst, scratch] at eq
      exact inside ⟨eq.1.symm, by omega, by omega⟩
  refine (block.before ((HasChart.goto (A.next l)).unless L.stop none)).mono (by omega) ?_
  rintro H input V₀ V ⟨V₁, compute, _, jump, rfl⟩
  refine ⟨fun M u exit rest => ?_, ?_⟩
  · simp only [query.after, query.effect] at rest
    exact (compute.1.exits.trans (.of_jump jump.1)).mono (by omega) le_rfl M u fun M' ch =>
      ⟨exit M' (ch.mono sub), rest _ M' (ch.mono sub) (written ch _ fun _ _ => rfl)⟩
  rintro T u _ rest s M φ ready rfl
  simp only [query.after, query.effect] at rest
  have kept := run ((T.x, s), fun j => L.view M (question.array, question.start + j)) input M
    (Sum.rec ready.keeps fun _ => (toBool_bit () _).symm) (T.given.changes ready.changes).2
  have read : List.ofFn (fun j : Fin question.length => L.view M (question.array, question.start + j)) =
    question.read (L.view M) := (first_eq_ofFn (s := fun j => L.view M (question.array, question.start + j))).symm
  simp only [read, T.hash_eq] at kept
  have ch := block.changes H input M
  have changes := ready.changes.trans (ch.mono sub)
  have hit : act H input M L.hit = _ := (kept (Sum.inl ())).trans (toBool_bit () _)
  have stop : act H input M L.stop = _ := (kept (Sum.inr (Sum.inl ()))).trans (toBool_bit () _)
  have exit := T.exit _ φ changes
  refine compute.2 _ _ _ (jump.2 _ _ _ ?_)
  rw [query.caught, stop]
  rw [hit] at exit
  generalize question.read (L.view M) = q at *
  by_cases target : h.target T.x s kind q
  · simp only [target, answers.target_le _ _ _ _ target, true_or, decide_true, ite_true, Bool.cond_true] at exit ⊢
    convert exit using 1
    ring
  by_cases marked : h.marks T.x s kind q
  · simpa [target, marked] using exit
  cases reply : (h.world T.x).response s kind q with
  | none => simpa [target, marked, reply] using exit
  | some y =>
    simpa [target, marked, reply] using rest y (s.next kind q) _ φ
      ⟨changes, fun j => kept (Sum.inr (Sum.inr (Sum.inl j))), hit.trans (decide_eq_false target)⟩
      (written ch y fun j lt =>
        ((kept (Sum.inr (Sum.inr (Sum.inr ⟨⟨j, lt⟩, ()⟩)))).trans (toBool_bit () _)).trans (by simp [reply]))

/-- A query in superposition: measure whether it is in the target, then whether it is marked, and then answer it. -/
theorem superposed_query [Nonempty A.Qubit] (answers : h.Answers cost) {a b wires}
    (instr : A.instr l = .superposedHash a b wires) (ha : a ≤ maxQuery) (hb : b ≤ maxQuery) :
    HasChart cost (L.Simulates h l cost) := by
  obtain ⟨t, t', le, inTarget, marked, answer⟩ := answers.superposed a ha b hb
  have room : cost ≤ L.blank.card := by simpa [blank] using Nat.le_mul_of_pos_left cost Fintype.card_pos
  have length := Complexity.len_prod (α := α) (β := σ)
  have apart (q) : L.qubit q ∉ L.blank := by simp [qubit, blank]
  rw [maxQuery_def] at hb
  let question : Fin a ↪ A.Qubit := .trans .inl wires
  obtain ⟨U, applies, action⟩ := Computes.applies (hash := fun p : X × Record => h.hash p.1)
    (u := fun p => (h.arg p.1, h.state p.1 p.2)) (v := fun p q j => (h.world p.1).hash p.2 (.ofFn q) j) answer
    (Sum.elim L.arg L.state) (wires.trans L.qubit) L.blank (by omega) fun _ => apart _
  refine (Computes.measure (hash := fun p : X × Record => h.hash p.1) (u := fun p => (h.arg p.1, h.state p.1 p.2))
    (φ := fun p q => h.target p.1 p.2 none (.ofFn q)) inTarget (Sum.elim L.arg L.state) (question.trans L.qubit) L.blank
    (by omega) (fun _ => apart _) L.hit none <|
    Computes.measure (hash := fun p : X × Record => h.hash p.1) (u := fun p => (h.arg p.1, h.state p.1 p.2))
      (φ := fun p q => h.marks p.1 p.2 none (.ofFn q)) marked (Sum.elim L.arg L.state) (question.trans L.qubit) L.blank
      (by omega) (fun _ => apart _) L.stop none (Block.before applies (.goto (A.next l)))).mono (by omega) ?_
  rintro H input V₀ V ⟨V₁, ⟨V₂, ⟨_, third, rfl⟩, second⟩, first⟩
  have after (m) : A.after l m = A.next l := by simp [Program.after, instr]
  have sub : {L.hit, L.stop} ⊆ cells L.own := by rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  have view {M M'} (ch : Changes {L.hit, L.stop} M M') : L.view M' = L.view M := funext fun _ => ch _ (by simp)
  refine ⟨fun M u exit rest => ?_, ?_⟩
  · simp only [after, instr] at rest
    exact (((first.1.mono le_rfl (D' := {L.hit, L.stop}) (by simp)).trans (second.1.mono le_rfl (by simp))).trans
      (third.1.mono le_rfl (Set.empty_subset _)).exits).mono (by omega) le_rfl M u fun M' ch =>
        ⟨exit M' (ch.mono sub), rest default M' (ch.mono sub) (view ch)⟩
  rintro T u _ rest s M φ ready rfl
  simp only [after, instr] at rest
  have still {M'} (ch : Changes {L.hit, L.stop} M M') (hit : M' L.hit = false) : T.Ready s M' :=
    ⟨ready.changes.trans (ch.mono sub), fun j => (ch _ (by simp)).trans (ready.state j), hit⟩
  let part (Z : Marks) (c : Bool) (φ : Ket (A.Qubit → Bool)) :=
    proj (fun z => decide (Z s none (.ofFn (z ∘ question))) = c) *ᵥ φ
  have split (Z φ) : normSq φ = normSq (part Z true φ) + normSq (part Z false φ) := by
    rw [← sum_outcomeProb φ fun z => decide (Z s none (.ofFn (z ∘ question))), Fintype.sum_bool]
    simp only [outcomeProb_eq_normSq, part]
  let O := onWires wires (xorOracle fun x j => (h.world T.x).hash s (.ofFn x) j)
  let φ' := part (h.target T.x) false φ
  let φ'' := part (h.marks T.x) false φ'
  let η := A.caughtFrom (h.world T.x) (h.marks T.x) (h.target T.x) (h.table h.input T.x) u (A.next l)
    (L.view M) s (O *ᵥ φ'')
  let r (c : Bool) := bif c then T.g false * normSq (part (h.marks T.x) true φ')
    else T.g false * normSq (O *ᵥ φ'') + (T.g true - T.g false) * η
  refine (congrArg (V₀.yields M _) ?_).mp (first.2 (T.x, s) M (T.lift φ)
    (bif · then T.g true * normSq (part (h.target T.x) true φ) else r true + r false) T.hash_eq ready.keeps (T.clean φ)
    fun c M₁ ch₁ hit => ?_)
  · have caught : A.caughtFrom (h.world T.x) (h.marks T.x) (h.target T.x) (h.table h.input T.x) (u + 1)
      (some l) (L.view M)
        s φ = normSq (part (h.target T.x) true φ) + η := by
      have unmarked : φ'' = proj (fun z => ¬ h.marks T.x s none (.ofFn (z ∘ question))) *ᵥ φ := by
        simp only [φ'', φ', part, mulVec_mulVec, proj_mul_proj, decide_eq_false_iff_not,
          fun q => and_iff_left_of_imp (mt (answers.target_le T.x s none q))]
      simp only [Program.caughtFrom, instr, after, η, unmarked, part, decide_eq_true_eq]
      rfl
    have norm : normSq (O *ᵥ φ'') = normSq φ'' := by
      simp only [O, onWires_xorOracle]
      exact (isIsometry_basisMap (involutive_answered _ _).injective).normSq_mulVec _
    simp only [caught, r, Bool.cond_true, Bool.cond_false, norm]
    rw [split (h.target T.x) φ, split (h.marks T.x) φ']
    ring
  replace ch₁ := ch₁.mono (D' := {L.hit, L.stop}) (by simp)
  refine (congrArg (Claim.yields _ M₁ · _) (T.proj (fun z => decide (h.target T.x s none (.ofFn (z ∘ question))) =
    c) φ)).mpr ?_
  cases c
  case true =>
    have exit := T.exit M₁ (part (h.target T.x) true φ) (ready.changes.trans (ch₁.mono sub))
    rw [hit] at exit
    exact exit
  refine second.2 (T.x, s) M₁ _ r T.hash_eq (still ch₁ hit).keeps (T.clean _) fun c M₂ ch₂ _ => ?_
  have ch := ch₁.trans (ch₂.mono (by simp))
  have ready := still ch ((ch₂ _ (by simp)).trans hit)
  refine (congrArg (Claim.yields _ M₂ · _) (T.proj (fun z => decide (h.marks T.x s none (.ofFn (z ∘ question))) =
    c) φ')).mpr ?_
  cases c
  case true => simpa only [ready.hit, Bool.cond_true, r] using T.exit M₂ (part (h.marks T.x) true φ') ready.changes
  have answered : U H M₂ *ᵥ T.lift φ'' = T.lift (O *ᵥ φ'') := by
    rw [← T.op O, onWires_onWires, onWires_xorOracle, ← action (T.x, s) M₂ _ ready.keeps (T.clean _), T.hash_eq]
  exact third.2 _ _ _ (answered ▸ rest default s M₂ _ ready (view ch))

theorem _root_.EKEM.Program.caughtFrom_zero_ket {W Z target input t} {l : Option A.Line} {m s} :
    A.caughtFrom W Z target input t l m s 0 = 0 := by
  have elim (o : Option (ℕ → Bool)) : o.elim (0 : ℝ) (fun _ => 0) = 0 := by cases o <;> rfl
  induction t generalizing l m s with
  | zero => cases l <;> rfl
  | succ t ih =>
    obtain _ | l := l
    · rfl
    rw [Program.caughtFrom]
    cases A.instr l <;> simp [ih, elim, -Option.elim_map]

/-- Every query is answered. Without qubits, a query in superposition is an empty classical one. -/
theorem query (answers : h.Answers cost) (fits : A.QueriesFit maxQuery)
    (isQuery : (A.instr l).operation ≠ .elementary) :
    HasChart cost (L.Simulates h l cost) := by
  have fits := fits l
  cases instr : A.instr l <;> simp only [instr, Instr.operation, ne_eq, not_true] at isQuery fits
  case hash question answer =>
    refine L.classical_query answers (kind := none) ⟨?_, ?_, ?_⟩ (fits _ _ _ rfl).1 (fits _ _ _ rfl).2 <;>
      simp [Program.caughtFrom, Program.after, instr, Instr.effect, World.response]
  case ask kind question answer =>
    refine L.classical_query answers (kind := some kind) ⟨?_, ?_, ?_⟩ (fits _ _ _ rfl).1 (fits _ _ _ rfl).2 <;>
      simp [Program.caughtFrom, Program.after, instr, Instr.effect, World.response]
  case superposedHash a b wires =>
    rcases isEmpty_or_nonempty A.Qubit with empty | _
    swap
    · exact L.superposed_query answers instr (fits _ _ _ rfl).1 (fits _ _ _ rfl).2
    let none : Register A.Array := ⟨A.output, 0, 0⟩
    have write (y m) : none.write y m = m := funext fun _ => ite_eq_right (by simp [none])
    obtain rfl : a = 0 := by_contra fun ne => empty.elim (wires (.inl ⟨0, by omega⟩))
    have oracle (f) : onWires wires (xorOracle f) = 1 := by
      rw [onWires_xorOracle, Subsingleton.elim (answered wires f) id, basisMap_id]
    have constant (p : Prop) (φ : Ket (A.Qubit → Bool)) : proj (fun _ => p) *ᵥ φ = if p then φ else 0 :=
      funext fun _ => by rw [proj_mulVec]; split_ifs <;> rfl
    refine L.classical_query answers (kind := .none) (question := none) (answer := none)
      ⟨by simp [Program.after, instr], by simp [instr, Instr.effect, write], fun W Z target input t m s φ => ?_⟩
      (Nat.zero_le _) (Nat.zero_le _)
    rw [show none.read m = [] from rfl]
    simp only [Program.caughtFrom, Program.after, instr, Instr.effect, World.response, List.ofFn_zero,
      oracle, one_mulVec,
      constant, write]
    by_cases hZ : Z s .none [] <;> by_cases ht : target s .none [] <;> simp [hZ, ht, A.caughtFrom_zero_ket, Record.next]

end EKEM.Machine.Cage
