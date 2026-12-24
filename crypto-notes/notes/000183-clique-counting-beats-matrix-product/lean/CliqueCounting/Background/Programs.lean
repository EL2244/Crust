import CliqueCounting.Definitions

/-! # Straight-line programs: putting them together, and turning them into circuits -/

namespace CliqueCounting

open Complexity Set

variable {F A ι κ : Type} [CommRing F] [CommRing A] [Algebra F A] {S S' T T' : Set A} {s s' : ℕ} {calls calls' : List ℕ}

theorem Computes.subset (h : Computes S s calls T) : S ⊆ T := by
  induction h with
  | start => exact Subset.rfl
  | op _ _ _ _ ih => exact ih.trans (subset_insert ..)
  | call _ _ _ ih => exact ih.trans subset_union_left

/-- One program after another. -/
theorem Computes.append (h : Computes S s calls T) (h' : Computes S' s' calls' T') (sub : S' ⊆ T) :
    Computes S (s + s') (calls' ++ calls) (T ∪ T') := by
  induction h' with
  | start => rwa [union_eq_left.2 sub]
  | op o _ ha hb ih => exact union_insert ▸ ih.op o (.inr ha) (.inr hb)
  | call _ hA hB ih => exact union_assoc .. ▸ ih.call (hA.trans subset_union_right) (hB.trans subset_union_right)

/-- From `S`, a program of cost at most `s` computes all of `T`, if a product of order `N` costs `price N`. -/
def Reaches (price : ℕ → ℕ) (S : Set A) (s : ℕ) (T : Set A) : Prop :=
  ∃ own calls T', Computes S own calls T' ∧ own + (calls.map price).sum ≤ s ∧ T ⊆ T'

namespace Reaches

variable {price : ℕ → ℕ} {a b : A}

theorem of_subset (sub : T ⊆ S) : Reaches price S s T := ⟨0, [], S, .start, Nat.zero_le _, sub⟩

theorem of_mem (mem : a ∈ S) : Reaches price S s {a} := of_subset (singleton_subset_iff.2 mem)

theorem mono (h : Reaches price S s T) (le : s ≤ s') (sub : T' ⊆ T) : Reaches price S s' T' :=
  let ⟨_, _, _, h, cost, all⟩ := h
  ⟨_, _, _, h, cost.trans le, sub.trans all⟩

theorem andThen (h : Reaches price S s T) (h' : Reaches price S' s' T') (sub : S' ⊆ S ∪ T) : Reaches price S (s + s') (T ∪ T') :=
  let ⟨_, _, _, h, cost, all⟩ := h
  let ⟨_, _, _, h', cost', all'⟩ := h'
  ⟨_, _, _, h.append h' (sub.trans (union_subset h.subset all)), by simp; omega, union_subset_union all all'⟩

theorem trans (h : Reaches price S s T) (h' : Reaches price T s' T') : Reaches price S (s + s') T' :=
  (h.andThen h' subset_union_right).mono le_rfl subset_union_right

theorem of_more (h : Reaches price S s T) (sub : S ⊆ S') : Reaches price S' s T := by
  simpa using (of_subset (s := 0) sub).trans h

theorem union (h : Reaches price S s T) (h' : Reaches price S s' T') : Reaches price S (s + s') (T ∪ T') :=
  h.andThen h' subset_union_left

theorem iUnion [Fintype ι] {T : ι → Set A} (h : ∀ i, Reaches price S s (T i)) : Reaches price S (Fintype.card ι * s) (⋃ i, T i) := by
  suffices ∀ I : Finset ι, Reaches price S (I.card * s) (⋃ i ∈ I, T i) by simpa using this .univ
  intro I
  induction I using Finset.cons_induction with
  | empty => exact of_subset (by simp)
  | cons i I _ ih => simpa [Nat.add_one_mul, add_comm s] using (h i).union ih

theorem op (o : ArithOp) (ha : Reaches price S s {a}) (hb : Reaches price S s' {b}) : Reaches price S (s + s' + 1) {o.eval a b} :=
  (ha.union hb).trans ⟨_, _, _, .op o .start (.inl rfl) (.inr rfl), le_rfl, singleton_subset_iff.2 (mem_insert ..)⟩

theorem sum (zero : 0 ∈ S) {f : ι → A} (h : ∀ i, Reaches price S s {f i}) (I : Finset ι) :
    Reaches price S ((s + 1) * I.card) {∑ i ∈ I, f i} := by
  induction I using Finset.cons_induction with
  | empty => exact of_mem zero
  | cons i I _ ih => exact ((h i).op .add ih).mono (by rw [Finset.card_cons]; grind) (by rw [Finset.sum_cons]; exact Subset.rfl)

theorem call {N : ℕ} (X Y : Matrix (Fin N) (Fin N) A) (hX : ∀ p, X.vec p ∈ S) (hY : ∀ p, Y.vec p ∈ S) :
    Reaches price S (price N) (range (X * Y).vec) :=
  ⟨_, _, _, .call .start (range_subset_iff.2 hX) (range_subset_iff.2 hY), by simp, subset_union_right⟩

end Reaches

/-! ## Programs and circuits -/

variable (F) in
/-- What a circuit is given: its inputs and the constants. -/
def given (x : ι → A) : Set A := range x ∪ range (algebraMap F A)

/-- Evaluating a circuit commutes with homomorphisms. -/
theorem map_eval {B : Type} [CommRing B] [Algebra F B] (φ : A →ₐ[F] B) (C : ArithCircuit F ι κ) (x : ι → A) (k : κ) :
    φ (C.eval x k) = C.eval (φ ∘ x) k := by
  have gate (t : ℕ) (lt : t < C.size) : φ (C.value x ⟨t, lt⟩) = C.value (φ ∘ x) ⟨t, lt⟩ := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      have op (o : ArithOp) (a b : A) : φ (o.eval a b) = o.eval (φ a) (φ b) := by cases o <;> simp [ArithOp.eval]
      rw [ArithCircuit.value, ArithCircuit.value, op]
      congr 1
      · rcases C.left ⟨t, lt⟩ with i | c | j
        exacts [rfl, φ.commutes c, ih j j.2 _]
      · rcases C.right ⟨t, lt⟩ with i | c | j
        exacts [rfl, φ.commutes c, ih j j.2 _]
  unfold ArithCircuit.eval
  rcases C.out k with i | c | j
  exacts [rfl, φ.commutes c, gate ..]

theorem eval_apply {E : Type} (C : ArithCircuit F ι κ) (x : ι → E → F) (k : κ) (e : E) : C.eval x k e = C.eval (x · e) k :=
  map_eval (Pi.evalAlgHom F _ e) C x k

/-- A circuit is a program. -/
theorem computes_eval (C : ArithCircuit F ι κ) (x : ι → A) : ∃ T, Computes (given F x) C.size [] T ∧ ∀ k, C.eval x k ∈ T := by
  have run (t : ℕ) (le : t ≤ C.size) : ∃ T, Computes (given F x) t [] T ∧
      ∀ w : ι ⊕ F ⊕ Fin t, Sum.elim x (Sum.elim (algebraMap F A) fun j : Fin t => C.value x ⟨j, j.2.trans_le le⟩) w ∈ T := by
    induction t with
    | zero => exact ⟨_, .start, by rintro (i | c | j); exacts [.inl ⟨i, rfl⟩, .inr ⟨c, rfl⟩, j.elim0]⟩
    | succ t ih =>
      obtain ⟨T, h, known⟩ := ih (Nat.le_of_succ_le le)
      refine ⟨insert (C.value x ⟨t, le⟩) T, by rw [ArithCircuit.value]; exact h.op _ (known _) (known _), ?_⟩
      rintro (i | c | j)
      exacts [.inr (known (.inl i)), .inr (known (.inr (.inl c))), j.lastCases (.inl rfl) fun j => .inr (known (.inr (.inr j)))]
  exact (run _ le_rfl).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

/-- A program without calls is a circuit. -/
theorem Computes.exists_circuit {x : ι → A} (h : Computes (given F x) s [] T) {f : κ → A} (mem : ∀ k, f k ∈ T) :
    ∃ C : ArithCircuit F ι κ, C.size = s ∧ C.eval x = f := by
  -- Let `v j` be the result of the operation number `j`.
  let Known (v : ℕ → A) (t : ℕ) (a : A) := ∃ w : ι ⊕ F ⊕ Fin t, Sum.elim x (Sum.elim (algebraMap F A) fun j : Fin t => v j) w = a
  have later {v t a} (h : Known v t a) {s t'} (new : A) (le : t ≤ s) (le' : t ≤ t') : Known (Function.update v s new) t' a := by
    obtain ⟨i | c | j, rfl⟩ := h
    exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl c), rfl⟩, ⟨.inr (.inr (j.castLE le')), Function.update_of_ne (j.2.trans_le le).ne ..⟩]
  obtain ⟨v, gates, known⟩ : ∃ v : ℕ → A,
      (∀ j : Fin s, ∃ (o : ArithOp) (a b : A), Known v j a ∧ Known v j b ∧ v j = o.eval a b) ∧ ∀ a ∈ T, Known v s a := by
    clear mem
    generalize none : ([] : List ℕ) = calls at h
    induction h with
    | start => exact ⟨0, nofun, by rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩); exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl c), rfl⟩]⟩
    | call => cases none
    | @op s _ T a b o _ ha hb ih =>
      obtain ⟨v, gates, known⟩ := ih none
      refine ⟨Function.update v s (o.eval a b), Fin.forall_fin_succ'.2 ⟨fun j => ?_, ?_⟩, ?_⟩
      · obtain ⟨o, a, b, ha, hb, eq⟩ := gates j
        exact ⟨o, a, b, later ha _ j.2.le le_rfl, later hb _ j.2.le le_rfl, (Function.update_of_ne j.2.ne ..).trans eq⟩
      · exact ⟨o, a, b, later (known a ha) _ le_rfl le_rfl, later (known b hb) _ le_rfl le_rfl, Function.update_self ..⟩
      · rintro c (rfl | hc)
        exacts [⟨.inr (.inr (Fin.last s)), Function.update_self ..⟩, later (known c hc) _ le_rfl s.le_succ]
  choose op a b ha hb result using gates
  choose left ha using ha
  choose right hb using hb
  choose out hout using fun k => known _ (mem k)
  let C : ArithCircuit F ι κ := ⟨s, op, left, right, out⟩
  have value (t : ℕ) (lt : t < s) : C.value x ⟨t, lt⟩ = v t := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rw [ArithCircuit.value, result ⟨t, lt⟩, ← ha, ← hb, funext fun i : Fin t => ih i i.2 (i.2.trans lt)]
  refine ⟨C, rfl, funext fun k => ?_⟩
  rw [← hout, ArithCircuit.eval, show C.value x = fun j => v j.1 from funext fun j => value j j.2]

/-- Every call can be replaced by a circuit that multiplies matrices. -/
theorem Reaches.exists_circuit {x : ι → A} {f : κ → A} {box : ∀ N, ArithCircuit F (Fin N × Fin N ⊕ Fin N × Fin N) (Fin N × Fin N)}
    (h : Reaches (fun N => (box N).size) (given F x) s (range f))
    (correct : ∀ N (X Y : Matrix (Fin N) (Fin N) A), (box N).eval (Sum.elim X.vec Y.vec) = (X * Y).vec) :
    ∃ C : ArithCircuit F ι κ, C.size ≤ s ∧ C.eval x = f := by
  obtain ⟨own, calls, T, h, cost, all⟩ := h
  obtain ⟨T', plain, sub⟩ : ∃ T', Computes (given F x) (own + (calls.map fun N => (box N).size).sum) [] T' ∧ T ⊆ T' := by
    clear cost all
    induction h with
    | start => exact ⟨_, .start, Subset.rfl⟩
    | op o _ ha hb ih =>
      obtain ⟨T', h, sub⟩ := ih
      exact ⟨_, Nat.add_right_comm .. ▸ h.op o (sub ha) (sub hb), insert_subset_insert sub⟩
    | @call _ _ _ N X Y _ hX hY ih =>
      obtain ⟨T', h, sub⟩ := ih
      obtain ⟨T'', inside, outputs⟩ := computes_eval (box N) (Sum.elim X.vec Y.vec)
      refine ⟨T' ∪ T'', ?_, union_subset_union sub (range_subset_iff.2 (correct N X Y ▸ outputs))⟩
      rw [List.map_cons, List.sum_cons, add_comm (box N).size, ← add_assoc]
      refine h.append inside ?_
      rintro _ (⟨p | p, rfl⟩ | constant)
      exacts [sub (hX ⟨p, rfl⟩), sub (hY ⟨p, rfl⟩), h.subset (.inr constant)]
  exact (plain.exists_circuit fun k => sub (all ⟨k, rfl⟩)).imp fun _ h => ⟨h.1.trans_le cost, h.2⟩

end CliqueCounting
