import Shared.Complexity.Classes.OracleCalculus
import Shared.Complexity.Classes.Witness

/-!
# Oracle algorithms from the rules, and back

`OTime` is the same as polynomial time for an `OracleAlgorithm`.
-/

noncomputable section

namespace Complexity

variable {α X Y Q A : Type} [Coded X] [Coded Y] [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A}

omit [Coded X] [Coded Y] [Coded Q] [Coded A] in
@[simp] theorem OracleAlgorithm.length_answers (M : OracleAlgorithm X Q A Y) (O : Q → A) (x : X) (k : ℕ) :
    (M.answers O x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [answers, ih]

/-- Running an algorithm whose answers are short. -/
theorem OracleAlgorithm.IsPolyTime.oTime_of_short {M : OracleAlgorithm X Q A Y} (h : M.IsPolyTime) {x : α → X}
    (hx : PTime e x) (short : PSize e fun a => M.answers (O a) (x a) (M.rounds (x a))) :
    OTime e (fun a => M.run (O a) (x a)) O := by
  have sub (a : α) {i k : ℕ} (le : i ≤ k) : (M.answers (O a) (x a) i).Sublist (M.answers (O a) (x a) k) := by
    induction k, le using Nat.le_induction with
    | base => exact .refl _
    | succ k _ ih => exact ih.trans (List.sublist_append_left ..)
  refine (OTime.trajectory (σ := fun a => M.answers (O a) (x a)) (h.rounds.ptime.pull x hx) PTime.nil short
    (fun a i hi => size_enc_le_of_sublist (sub a hi)) ?_).apply (fun a l => M.output (x a) l)
    (h.output.ptime.pull (fun p : Σ _ : α, List A => (x p.1, p.2)) (hx.weaken.pair PTime.var))
  let c (p : Σ a, Fin (M.rounds (x a))) : Tree := enc ((e p.1, p.2.val), M.answers (O p.1) (x p.1) p.2)
  have base : PTree c fun p => e p.1 := PTree.self.fst.fst
  have done : PTime c fun p => M.answers (O p.1) (x p.1) p.2 := PTree.self.snd
  exact (OTime.ask_of_short (O := fun p => O p.1)
    (h.query.ptime.pull (e' := c) (fun p => (x p.1, M.answers (O p.1) (x p.1) p.2)) ((hx.pull _ base).pair done))
    ((PBound.pull short _ base).of_le fun p => size_enc_le_of_mem ((sub p.1 p.2.2).subset (by simp [answers])))).apply
    (fun p r => M.answers (O p.1) (x p.1) p.2 ++ [r]) (done.weaken.append (PTime.var.cons .nil))

theorem OracleAlgorithm.IsPolyTime.psize_answers [Finite A] {M : OracleAlgorithm X Q A Y} (h : M.IsPolyTime) {x : α → X}
    (hx : PTime e x) : PSize e fun a => M.answers (O a) (x a) (M.rounds (x a)) :=
  (Bounded.const A).psize_list ((h.rounds.ptime.pull x hx).pbound.of_le fun a => by simp)

theorem OracleAlgorithm.IsPolyTime.oTime [Finite A] {M : OracleAlgorithm X Q A Y} (h : M.IsPolyTime) {x : α → X}
    (hx : PTime e x) : OTime e (fun a => M.run (O a) (x a)) O := h.oTime_of_short hx (h.psize_answers hx)

/-- The table after one more answer. It stays as it is if no question is open. -/
private def record (open? : List (Tree × Tree) → Option Q) (T : List (Tree × Tree)) (r : A) : List (Tree × Tree) :=
  (open? T).elim T fun q => T ++ [(enc q, enc r)]

private theorem ptime_record {open? : X → List (Tree × Tree) → Option Q} {B : X → ℕ}
    (h : PTime (enc : X × List (Tree × Tree) → Tree) fun p => open? p.1 p.2) (hB : PTime enc B)
    (short : ∀ y T q, open? y T = some q → (enc q).size ≤ B y) :
    PTime (enc : X × List A → Tree) fun p => p.2.foldl (record (open? p.1)) [] := by
  have size (y : X) (l : List A) (T) :
      (enc (l.foldl (record (open? y)) T)).size ≤ (enc T).size + l.length * (B y + 1) + (enc l).size := by
    induction l generalizing T with
    | nil => simp
    | cons r l ih =>
      have : (enc (record (open? y) T r)).size ≤ (enc T).size + (B y + 1) + (enc r).size + 1 := by
        unfold record
        cases hq : open? y T with
        | none => simp only [Option.elim_none]; omega
        | some q =>
          have : (enc (T ++ [(enc q, enc r)])).size + 1 = (enc T).size + ((enc q).size + (enc r).size + 1 + 1 + 1) :=
            size_enc_append ..
          have := short _ _ _ hq
          simp only [Option.elim_some]
          omega
      refine (ih _).trans ?_
      rw [size_enc_cons, List.length_cons, Nat.succ_mul]
      omega
  have bound : PTime (enc : X × List A → Tree) fun p => B p.1 := hB.pull Prod.fst PTime.self.fst
  refine PTime.foldl_of_small (f := fun p : X × List A => record (open? p.1)) PTime.self.snd .nil ?_
    (((PBound.const 1).add (PTime.self.snd.length.pbound.mul (bound.pbound.add (.const 1)))).add PTime.self.snd.size)
    fun p i => (size ..).trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by simp)))
      (size_enc_le_of_sublist (List.take_sublist ..)))
  let c := ext (ext (enc : X × List A → Tree) fun _ => List (Tree × Tree)) fun _ => A
  have question : PTime c fun p => open? p.1.1.1 p.1.2 :=
    h.pull (e' := c) (fun p => (p.1.1.1, p.1.2)) (PTree.self.fst.fst.fst.node PTree.self.fst.snd)
  have old : PTime c fun p => p.1.2 := PTree.self.fst.snd
  have entry : PTime (ext c fun _ => Q) fun p => (enc p.2, enc p.1.2) := PTree.self.snd.node PTree.self.fst.snd
  exact question.optionElim (f := fun (p : Σ _ : Σ _ : X × List A, List (Tree × Tree), A) q =>
    p.1.2 ++ [(enc q, enc p.2)]) old (old.weaken.append (entry.cons .nil))

/-- **One algorithm serves all the oracles.** The elements `q₀` and `y₀` are used when the answers make no sense, and
`q₀` also once the result is known. -/
theorem OTime.exists_algorithm_of_short {x : α → X} {f : α → Y} (h : OTime (fun a => enc (x a)) f O) (q₀ : Q) (y₀ : Y)
    (idle : PSize (fun a => enc (x a)) fun a => O a q₀) (hQ : Recognized (enc : Unit → Tree) fun _ => Q := by ptime)
    (hY : Recognized (enc : Unit → Tree) fun _ => Y := by ptime) :
    ∃ M : OracleAlgorithm X Q A Y, M.IsPolyTime ∧ (∀ a, M.run (O a) (x a) = f a) ∧
      PSize (fun a => enc (x a)) fun a => M.answers (O a) (x a) (M.rounds (x a)) := by
  obtain ⟨R, S, hR, ⟨c, hS⟩, -, res⟩ := h
  obtain ⟨F, hF, same⟩ := hR.exists_on_trees (.inl .nil)
  let B (y : X) : ℕ := (codeLength y + 1) ^ c
  have hB : PTime enc B := by unfold B; ptime
  replace hS (a) : (enc (answerTable (O a) (S a))).size ≤ B (x a) := by simpa only [B, codeLength_eq] using hS a
  have state : PTime (enc : X × List (Tree × Tree) → Tree) fun p => F (enc p) := hF.pull enc PTree.self
  let open? (y : X) (T : List (Tree × Tree)) : Option Q := (F (enc (y, T))).getLeft?.bind fun t =>
    if codeLength t ≤ B y then ofCode Q t else none
  have hopen : PTime (enc : X × List (Tree × Tree) → Tree) fun p => open? p.1 p.2 :=
    state.getLeft?.optionBind (f := fun p t => if codeLength t ≤ B p.1 then ofCode Q t else none)
      (.ite (by unfold B; ptime) (.ofCode (hQ.pull (fun _ => ()) (.const _)) .var) .none)
  have short (y T q) (h : open? y T = some q) : (enc q).size ≤ B y := by
    obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with le
    rw [ofCode_eq_some.1 h]
    exact (codeLength_eq t).ge.trans le
  have table := ptime_record (A := A) hopen hB short
  let M : OracleAlgorithm X Q A Y := ⟨B, fun y l => (open? y (l.foldl (record (open? y)) [])).getD q₀,
    fun y l => ((F (enc (y, l.foldl (record (open? y)) []))).getRight?.bind fun t => ofCode Y t).getD y₀⟩
  have progress (a : α) (k : ℕ) : ∃ T, (M.answers (O a) (x a) k).foldl (record (open? (x a))) [] = answerTable (O a) T ∧
      T.Nodup ∧ T ⊆ S a ∧ (R a T = .inr (enc (f a)) ∨ T.length = k) ∧
      ∀ r ∈ M.answers (O a) (x a) k, (enc r).size ≤ B (x a) + (enc (O a q₀)).size := by
    induction k with
    | zero => exact ⟨[], rfl, .nil, List.nil_subset _, .inr rfl, nofun⟩
    | succ k ih =>
      obtain ⟨T, eq, nodup, sub, count, small⟩ := ih
      have next : M.answers (O a) (x a) (k + 1) =
          M.answers (O a) (x a) k ++ [O a ((open? (x a) (answerTable (O a) T)).getD q₀)] := by rw [← eq]; rfl
      have value : F (enc (x a, answerTable (O a) T)) = R a T := same (a, T)
      simp only [next, List.foldl_append, eq, List.foldl_cons, List.foldl_nil, record, List.forall_mem_append,
        List.forall_mem_singleton]
      rcases res a T with done | ⟨q, mem, new, ask⟩
      · rw [show open? (x a) (answerTable (O a) T) = none by simp [open?, value, done]]
        exact ⟨T, rfl, nodup, sub, .inl done, small, Nat.le_add_left ..⟩
      · have size := (size_le_size_answerTable (O a) mem).trans (hS a)
        have le : codeLength (enc q) ≤ B (x a) := (codeLength_eq _).trans_le (by omega : (enc q).size ≤ _)
        rw [show open? (x a) (answerTable (O a) T) = some q by simp [open?, value, ask, le]]
        refine ⟨T ++ [q], by simp [answerTable], ?_, List.append_subset.2 ⟨sub, by simpa⟩,
          .inr (by simpa [ask] using count), small, (by omega : (enc (O a q)).size ≤ _)⟩
        exact List.nodup_append.2 ⟨nodup, by simp, fun q' h _ h' eq => new (List.mem_singleton.1 h' ▸ eq ▸ h)⟩
  refine ⟨M, ⟨hB.polyTime, ?_, ?_, ?_⟩, fun a => ?_, ?_⟩
  · exact ((hopen.pull (fun p : X × List A => (p.1, _)) (PTime.self.fst.pair table)).optionGetD (.const q₀)).polyTime
  · exact (((state.pull (fun p : X × List A => (p.1, _)) (PTime.self.fst.pair table)).getRight?.optionBind
      (f := fun _ t => ofCode Y t) (.ofCode (hY.pull (fun _ => ()) (.const _)) .var)).optionGetD (.const y₀)).polyTime
  · obtain ⟨d, hd⟩ := hB.pbound.add (.const (enc q₀).size)
    refine ⟨d, fun y l _ => ?_⟩
    rw [codeLength_eq, codeLength_eq]
    refine le_trans ?_ (hd y)
    change (enc ((open? y _).getD q₀)).size ≤ B y + (enc q₀).size
    cases h : open? y _ with
    | none => exact Nat.le_add_left ..
    | some q => exact (short _ _ _ h).trans (Nat.le_add_right ..)
  · obtain ⟨T, eq, nodup, sub, count, -⟩ := progress a (B (x a))
    have few : (S a).length < B (x a) := by simpa [answerTable] using (length_lt_size_enc _).trans_le (hS a)
    have : T.length ≤ (S a).length := (nodup.subperm sub).length_le
    have value : F (enc (x a, answerTable (O a) T)) = _ := (same (a, T)).trans (count.resolve_right (by omega))
    change ((F (enc (x a, (M.answers (O a) (x a) (B (x a))).foldl _ []))).getRight?.bind _).getD y₀ = _
    simp [eq, value]
  · have rounds := (hB.pull (e' := fun a => enc (x a)) x .self).pbound
    refine ((rounds.mul ((rounds.add idle).add (.const 1))).add (.const 1)).of_le fun a => ?_
    obtain ⟨T, -, -, -, -, small⟩ := progress a (B (x a))
    simpa using size_enc_list_le small

theorem OTime.exists_algorithm [Finite A] [Nonempty Q] [Nonempty Y] {x : α → X} {f : α → Y}
    (h : OTime (fun a => enc (x a)) f O) (hQ : Recognized (enc : Unit → Tree) fun _ => Q := by ptime)
    (hY : Recognized (enc : Unit → Tree) fun _ => Y := by ptime) :
    ∃ M : OracleAlgorithm X Q A Y, M.IsPolyTime ∧ ∀ a, M.run (O a) (x a) = f a :=
  (h.exists_algorithm_of_short Classical.ofNonempty Classical.ofNonempty ((Bounded.const A).psize _) hQ hY).imp
    fun _ h => ⟨h.1, h.2.1⟩

theorem PolyTimeWith.oTime {O : Q → A} {f : X → Y} (h : PolyTimeWith O f) : OTime enc f fun _ => O := by
  obtain ⟨M, hM, rfl, c, short⟩ := h
  exact hM.oTime_of_short (O := fun _ => O) PTime.self ⟨c, by simpa only [codeLength_eq] using short⟩

theorem OTime.polyTimeWith [Nonempty Q] [Nonempty Y] {O : Q → A} {f : X → Y} (h : OTime enc f fun _ => O)
    (hQ : Recognized (enc : Unit → Tree) fun _ => Q := by ptime)
    (hY : Recognized (enc : Unit → Tree) fun _ => Y := by ptime) : PolyTimeWith O f := by
  obtain ⟨M, hM, run, c, short⟩ := h.exists_algorithm_of_short (x := fun x => x) Classical.ofNonempty
    Classical.ofNonempty (.const _) hQ hY
  exact ⟨M, hM, funext run, c, by simpa only [codeLength_eq] using short⟩

end Complexity
