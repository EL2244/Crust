import LongSecrets.Linear.Equivalence
/-!
# From permutation branching programs to CDS protocols (Sections 4.1 and 7.1)

The runs of a program from all its initial states form disjoint paths. The protocol puts a random element on every vertex, hides
one coordinate of the secret at the start of a path, and lets the referee walk back from the ends that are revealed.
-/
noncomputable section
namespace LongSecrets
open Finset Module Equiv
variable {ι : Type} {X : ι → Type} {V α : Type}

/-- An object that *reads* one input: it is chosen by one server, as a function of that server's input. -/
structure Reads (X : ι → Type) (α : Type) where
  server : ι
  choose : X server → α

/-- The object that is chosen on the inputs `x`. -/
def Reads.on (o : Reads X α) (x : ∀ i, X i) : α := o.choose (x o.server)

/-- **Definition 7.3.** A permutation branching program is a list of instructions, each a permutation of the states that reads one
input. -/
abbrev Program (X : ι → Type) (V : Type) := List (Reads X (Perm V))

/-- The permutation that takes the initial state to the final state. -/
def run : Program X V → (∀ i, X i) → Perm V
  | [], _ => .refl V
  | I :: p, x => (I.on x).trans (run p x)

/-- The number of instructions that read input `i`. -/
def turns [DecidableEq ι] (p : Program X V) (i : ι) : ℕ := (p.map (·.server)).count i

/-- Both the first and the last instruction read input `i`. -/
def OpensAndCloses (p : Program X V) (i : ι) : Prop := p.head?.map (·.server) = some i ∧ p.getLast?.map (·.server) = some i

/-- **Definition 7.3.** Whatever the initial state, the program adds `f x` to a balanced marked bit. -/
def ComputesFromEveryState [Fintype V] (p : Program X V) (f : (∀ i, X i) → Bool) : Prop :=
  ∃ mark : V → ZMod 2, #{v | mark v = 0} = #{v | mark v = 1} ∧ ∀ x v, mark (run p x v) = mark v + if f x then 1 else 0

@[simp] theorem run_nil (x : ∀ i, X i) (v : V) : run [] x v = v := rfl

@[simp] theorem run_cons (I : Reads X (Perm V)) (p : Program X V) (x v) : run (I :: p) x v = run p x (I.on x v) := rfl

@[simp] theorem run_append (p q : Program X V) (x v) : run (p ++ q) x v = run q x (run p x v) := by
  induction p generalizing v <;> simp [*]

theorem turns_append [DecidableEq ι] (p q : Program X V) (i : ι) : turns (p ++ q) i = turns p i + turns q i := by simp [turns]

/-! ## The protocol (Lemma 7.2) -/

section Paths
variable (F : Type) [Field F] [Finite F] [Fintype V] {L : ℕ} (first last : Reads X (Fin L ↪ V)) (p : Program X V)

/-- There is a role for each of the two subsets (`false` for the first and `true` for the last), and one for each permutation. -/
def roleServer : Bool ⊕ Fin p.length → ι
  | .inl false => first.server
  | .inl true => last.server
  | .inr t => p[t].server

/-- The random element at time `t` and state `v`. -/
def vertex {T : ℕ} (t : Fin (T + 1)) (v : V) : (Fin L → F) × (Fin (T + 1) → V → F) →ₗ[F] F :=
  ⟨⟨fun sr => sr.2 t v, fun _ _ => rfl⟩, fun _ _ => rfl⟩

open LinearMap in
/-- The three kinds of message are the secret minus the random elements of the states `first`, the random elements of the states
`last`, and the differences along the edges of a permutation. -/
def pathProtocol : LinearProtocol F L fun role => X (roleServer first last p role) where
  Coins := Fin (p.length + 1) → V → F
  Message role := Fin (role.elim (fun _ => L) fun _ => Fintype.card V) → F
  encode
    | .inl false, a => fst F _ _ - pi fun l : Fin L => vertex F 0 (first.choose a l)
    | .inl true, a => pi fun l : Fin L => vertex F (Fin.last _) (last.choose a l)
    | .inr t, a => pi fun k : Fin (Fintype.card V) =>
        let v := (Fintype.equivFin V).symm k
        vertex F t.castSucc v - vertex F t.succ (p[t].choose a v)

/-- **Lemma 7.2.** The subsets `V_in` and `V_out` are given as lists `first` and `last` of `L` distinct states. -/
theorem exists_protocol_of_paths [DecidableEq ι] (f : (∀ i, X i) → Bool)
    (joined : ∀ x, f x = true → ∀ l, ∃ l', last.on x l' = run p x (first.on x l))
    (apart : ∀ x, f x = false → ∀ l l', last.on x l' ≠ run p x (first.on x l)) :
    ∃ π : LinearProtocol F L X, π.IsFor f ∧
      ∀ i, π.size i = turns p i * Fintype.card V + (if first.server = i then L else 0) + if last.server = i then L else 0 := by
  have step (x) (t : Fin p.length) (v) : run (p.take (t + 1)) x v = p[t].on x (run (p.take t) x v) := by
    rw [List.take_succ_eq_append_getElem t.2, run_append]; rfl
  refine ⟨(pathProtocol F first last p).assign (roleServer first last p) fun _ => id,
    LinearProtocol.IsFor.assign_of (fun x hx s (r : _ → V → F) zero => ?_) fun x hx s => ?_, fun i => ?_⟩
  · -- If all differences are zero, the random element is constant along each path.
    have constant (v) (t : Fin (p.length + 1)) : r t (run (p.take t) x v) = r 0 v := by
      induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        have edge : ∀ v, r t.castSucc v - r t.succ (p[t].on x v) = 0 :=
          (Fintype.equivFin V).symm.surjective.forall.2 (congrFun (zero (.inr t)))
        rw [← ih, Fin.val_succ, step]
        exact (sub_eq_zero.1 (edge _)).symm
    funext l
    obtain ⟨l', hl'⟩ := joined x hx l
    have start : s l - r 0 (first.on x l) = 0 := congrFun (zero (.inl false)) l
    have finish : r (Fin.last _) (last.on x l') = 0 := congrFun (zero (.inl true)) l'
    rw [← constant _ (Fin.last _), Fin.val_last, List.take_length, ← hl', finish, sub_zero] at start
    exact start
  · -- Put each coordinate of the secret all along its own path, and zero on the other paths.
    let g : V → F := Function.extend (first.on x) s 0
    refine ⟨fun t v => g ((run (p.take t) x).symm v), ?_⟩
    rintro ((_ | _) | t)
    · exact funext fun l => sub_eq_zero.2 ((first.on x).injective.extend_apply s 0 l).symm
    · refine funext fun l' => Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => apart x hx l l' ?_
      rw [hl, Fin.val_last, List.take_length, apply_symm_apply]
      rfl
    · have back (v) : (run (p.take t) x).symm v = (run (p.take (t + 1)) x).symm (p[t].on x v) := by
        rw [eq_symm_apply, step, apply_symm_apply]
      exact funext fun k => sub_eq_zero.2 (congrArg g (back _))
  · have size (role) : (pathProtocol F first last p).size role = role.elim (fun _ => L) fun _ => Fintype.card V := finrank_fin_fun F
    have count (q : Program X V) :
        ∑ t : Fin q.length, (if q[t].server = i then Fintype.card V else 0) = turns q i * Fintype.card V := by
      induction q with
      | nil => simp [turns]
      | cons I q ih =>
        refine (Fin.sum_univ_succ _).trans ((congrArg _ ih).trans ?_)
        by_cases h : I.server = i <;> simp [turns, h, add_mul, add_comm]
    rw [LinearProtocol.size_assign, Fintype.sum_sum_type, Fintype.sum_bool, ← count, add_comm, add_assoc, add_comm (ite _ L 0)]
    simp only [size]
    rfl

end Paths

/-! ## Programs that compute from every state (Corollary 7.4) -/

variable [DecidableEq ι] [Fintype V] {p : Program X V} {f : (∀ i, X i) → Bool} {L T : ℕ}

/-- **Corollary 7.4.** Half the states carry a coordinate of the secret, so each turn costs twice the length of the secret. A server
that has both the first and the last instruction gets one turn free. -/
theorem ComputesFromEveryState.exists_protocol (h : ComputesFromEveryState p f) (F : Type) [Field F] [Finite F]
    (long : 2 ≤ p.length) (width : Fintype.card V = 2 * L) :
    ∃ π : LinearProtocol F L X, π.IsFor f ∧
      ∀ i, π.size i ≤ 2 * turns p i * L ∧ (OpensAndCloses p i → π.size i ≤ 2 * (turns p i - 1) * L) := by
  obtain ⟨mark, balanced, computes⟩ := h
  obtain ⟨I, q, J, rfl⟩ : ∃ I q J, p = I :: q ++ [J] := by
    obtain _ | ⟨I, p⟩ := p
    · simp at long
    obtain rfl | ⟨q, J, rfl⟩ := p.eq_nil_or_concat
    · simp at long
    · exact ⟨I, q, J, by simp⟩
  -- List the states with each value of the marked bit.
  have half (z : ZMod 2) : ∃ e : Fin L ↪ V, ∀ v, mark v = z ↔ ∃ l, e l = v := by
    have total := card_filter_add_card_filter_not (s := univ) (mark · = 0)
    simp only [show ∀ z : ZMod 2, ¬z = 0 ↔ z = 1 by decide, card_univ] at total
    have e : Fin L ≃ {v // mark v = z} := Fintype.equivOfCardEq <| by
      rw [Fintype.card_fin, Fintype.card_subtype]
      obtain rfl | rfl : z = 0 ∨ z = 1 := by revert z; decide
      all_goals omega
    exact ⟨e.toEmbedding.trans (.subtype _), fun v => ⟨fun h => ⟨e.symm ⟨v, h⟩, by simp⟩, fun ⟨l, h⟩ => h ▸ (e l).2⟩⟩
  choose e he using half
  have result (x l) : mark (J.on x (run q x (I.on x (e 0 l)))) = if f x then 1 else 0 := by
    simpa [(he 0 _).2 ⟨l, rfl⟩] using computes x (e 0 l)
  -- The first and the last instruction are absorbed into the two subsets.
  obtain ⟨π, isFor, size⟩ := exists_protocol_of_paths F ⟨I.server, fun a => (e 0).trans (I.choose a).toEmbedding⟩
    ⟨J.server, fun a => (e 1).trans (J.choose a).symm.toEmbedding⟩ q f
    (fun x hx l => ((he 1 _).1 ((result x l).trans (ite_eq_left hx))).imp fun _ => (J.on x).symm_apply_eq.2)
    fun x hx l l' h => by simpa [hx] using (result x l).symm.trans ((he 1 _).2 ⟨l', (J.on x).symm_apply_eq.1 h⟩)
  refine ⟨π, isFor, fun i => ?_⟩
  have size : π.size i = (2 * turns q i + (if I.server = i then 1 else 0) + if J.server = i then 1 else 0) * L := by
    rw [size, width]
    split_ifs <;> ring
  simp only [size, OpensAndCloses, List.getLast?_concat]
  refine ⟨Nat.mul_le_mul_right L ?_, fun ends => Nat.mul_le_mul_right L ?_⟩
  · simp [turns, List.count_cons]
    grind
  · simp [turns, List.count_cons] at ends ⊢
    grind

/-- The ratio is twice the number of turns that a server pays for. -/
theorem ComputesFromEveryState.hasProtocol [Finite ι] [Nonempty V] (h : ComputesFromEveryState p f) (F : Type) [Field F] [Finite F]
    (long : 2 ≤ p.length) (width : Fintype.card V = 2 * L) (cost : ∀ i, turns p i ≤ T ∨ turns p i ≤ T + 1 ∧ OpensAndCloses p i) :
    HasProtocol F f L (2 * T) := by
  obtain ⟨π, isFor, size⟩ := h.exists_protocol F long width
  refine hasProtocol_iff.2 ⟨by have := Fintype.card_pos (α := V); omega, by positivity, π, isFor, fun i => ?_⟩
  norm_cast
  obtain few | ⟨few, ends⟩ := cost i
  · exact (size i).1.trans (Nat.mul_le_mul_right L (by omega))
  · exact ((size i).2 ends).trans (Nat.mul_le_mul_right L (by omega))

end LongSecrets
