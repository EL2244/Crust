import QuantumIdealCipher.Compiler.Instructions
import QuantumIdealCipher.Oracles.Held

/-! # What the circuit for each instruction does to a symbolic state

Most of this is bookkeeping. Two lemmas justify the meaning of programs, which hides the machine's other registers.

* A test on the machine has the outcome that the program expects (`passes_layout`).
* A word from the pool may be given any name under which it is uniform, and the oracle then holds the same entries as
  before (`links_naming`). -/

noncomputable section
namespace QuantumIdealCipher.Machine
open OracleCircuit Submodule
variable {σ : Shape} {C W X I V : Type} {L D m k : ℕ} {st : Stack D m}

/-! ## The stack -/

/-- The slots from `k` on are blank. -/
def Clean (k : ℕ) (st : Stack D m) : Prop := ∀ i : Fin D, k ≤ i.val → st i = 0

theorem Clean.below (h : Clean k st) : below k st = st :=
  funext fun i => ite_eq_left_iff.2 fun hi => (h i (not_lt.1 hi)).symm

theorem Clean.addSlot (h : Clean k st) (v : Word m) : Clean (k + 1) (addSlot k v st) :=
  fun i hi => (ite_eq_right (by omega)).trans (h i (by omega))

theorem Clean.slot (h : Clean k st) (room : k < D) (v : Word m) : slot k (Machine.addSlot k v st) = v := by
  rw [Machine.slot, Finset.sum_eq_single ⟨k, room⟩ (fun i _ hi => ite_eq_right fun e => hi (Fin.ext e)) (by simp)]
  simp [Machine.addSlot, h ⟨k, room⟩ le_rfl]

/-! ## The pool -/

theorem rank_eq (p : Pool L) : (rank p : ℤ) = p.position + L := by
  obtain ⟨_ | _, i, hi⟩ := p <;> simp only [rank, Pool.position, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem rank_lt {p q : Pool L} : rank p < rank q ↔ p.position < q.position := by
  rw [← Int.ofNat_lt, rank_eq, rank_eq, add_lt_add_iff_right]

theorem position_injective : Function.Injective (Pool.position (L := L)) := by
  rintro ⟨upper, i⟩ ⟨upper', j⟩ same
  rw [Prod.mk.injEq, Fin.ext_iff]
  cases upper <;> cases upper' <;> simp [Pool.position] at same ⊢ <;> omega

theorem exists_position {h : ℤ} (low : -L ≤ h) (high : h < L) : ∃ p : Pool L, p.position = h := by
  rcases le_or_gt 0 h with upper | lower
  · exact ⟨(true, ⟨h.toNat, by omega⟩), show (h.toNat : ℤ) = h by omega⟩
  · exact ⟨(false, ⟨(-h - 1).toNat, by omega⟩), show -((-h - 1).toNat + 1 : ℤ) = h by omega⟩

theorem raise_flags (p : Pool L) : raise (Pool.flags L p.position) = Pool.flags L (p.position + 1) := by
  funext q
  simp only [raise, Pool.flags, rank_lt, decide_eq_true_eq, decide_eq_decide]
  exact ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨p, by omega, le_rfl⟩⟩

theorem lower_flags (p : Pool L) : lower (Pool.flags L (p.position + 1)) = Pool.flags L p.position := by
  funext q
  simp only [lower, Pool.flags, rank_lt, decide_eq_true_eq, decide_eq_decide]
  exact ⟨fun above => not_lt.1 fun lt => absurd (above p lt) (by omega), fun _ _ _ => by omega⟩

theorem lowestFresh_flags (p : Pool L) : lowestFresh (Pool.flags L p.position) = some p := by
  have test (q : Pool L) : (Pool.flags L p.position q && !raise (Pool.flags L p.position) q) = true ↔ q = p := by
    rw [raise_flags, ← position_injective.eq_iff]
    simp only [Pool.flags, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  cases h : lowestFresh (Pool.flags L p.position) with
  | none => exact absurd ((test p).2 rfl) (List.find?_eq_none.1 h p (Complexity.mem_allOf p))
  | some q => exact congrArg some ((test q).1 (List.find?_some h :))

/-! ## The words -/

/-- The arguments and the answer in the port, the program's words, the pool, and the second copy of the words. -/
def layout (a : σ.Arg → V) (b : Fin σ.width → V) (x : W → V) (pool : Pool L → Option V) (y : W → V) :
    σ.Port ⊕ Words W L → Option V :=
  Sum.elim (fun i => some (Sum.elim a b i)) (Sum.elim (fun i => some (x i)) (Sum.elim pool fun i => some (y i)))

variable [AddCommGroup V] {pool : Pool L → Option V} {a a' : σ.Arg → V} {b : Fin σ.width → V} {x x' y y' : W → V}
  {c : FullControl σ C L D m} {h : ℤ}

variable (σ L) in
/-- The words between two instructions, with the pool at height `h`. -/
abbrev resting (x : W → V) (h : ℤ) : σ.Port ⊕ Words W L → Option V := layout 0 0 x (Pool.words L h) 0

theorem state_eq (s : C × (W → V)) (h : ℤ) :
    state σ L st s h = (((false, default), (s.1, Pool.flags L h), st), resting σ L s.2 h) :=
  Prod.ext rfl (funext fun i => by rcases i with (_ | _) | _ <;> rfl)

/-- The named words are the program's, and zeros. -/
theorem forall_resting {P : σ.Port ⊕ Words W L → V → Prop} (port : ∀ i, P (.inl i) 0)
    (others : ∀ i, P (.inr (.inr i)) 0) :
    (∀ i v, resting σ L x h i = some v → P i v) ↔ ∀ i, P (.inr (.inl i)) (x i) := by
  refine ⟨fun all i => all _ _ rfl, ?_⟩
  rintro own ((i | i) | i | i | i) v named
  case inr.inl => exact Option.some.inj named ▸ own i
  case inr.inr.inl => exact Option.some.inj (Option.ite_none_left_eq_some.1 named).2 ▸ others _
  case inr.inr.inr => exact Option.some.inj named ▸ others _
  all_goals exact Option.some.inj named ▸ port _

variable [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V}

theorem namedSpan_resting : namedSpan (resting σ L x h) = span F2 (Set.range x) := by
  refine eq_of_forall_ge_iff fun K => ?_
  rw [namedSpan_le, span_le, Set.range_subset_iff]
  exact forall_resting (P := fun _ v => v ∈ K) (fun _ => K.zero_mem) fun _ => K.zero_mem

variable [Fintype W] [DecidableEq W]

theorem links_toCopy {M} (h : ∀ i, y' i = y i + combine x (M c.2.2 c.2.1.1 i)) :
    Links O K [some (toCopy M)] (c, layout a b x pool y) (c, layout a b x pool y') :=
  .addition x y (fun _ _ => by simp) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg some (h i)) fun
    | .inr (.inr (.inr i)) => .inr ⟨i, rfl⟩
    | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) => .inl rfl

theorem links_fromCopy {M} (h : ∀ i, x' i = x i + combine y (M c.2.2 c.2.1.1 i)) :
    Links O K [some (fromCopy M)] (c, layout a b x pool y) (c, layout a b x' pool y) :=
  .addition y x (fun _ _ => by simp) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg some (h i)) fun
    | .inr (.inl i) => .inr ⟨i, rfl⟩
    | .inl _ | .inr (.inr _) => .inl rfl

theorem links_toPort {M} (h : ∀ i, a' i = a i + combine x (M c.2.2 c.2.1.1 i)) :
    Links O K [some (toPort M)] (c, layout a b x pool y) (c, layout a' b x pool y) :=
  .addition x a (fun _ _ => by simp) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg some (h i)) fun
    | .inl (.inl i) => .inr ⟨i, rfl⟩
    | .inl (.inr _) | .inr _ => .inl rfl

theorem links_fromPort {M} (h : ∀ i, x' i = x i + combine b (M c.2.2 c.2.1.1 i)) :
    Links O K [some (fromPort M)] (c, layout a b x pool y) (c, layout a b x' pool y) :=
  .addition b x (fun _ _ => by simp) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg some (h i)) fun
    | .inr (.inl i) => .inr ⟨i, rfl⟩
    | .inl _ | .inr (.inr _) => .inl rfl

theorem links_query :
    Links O K [none] (c, layout a 0 x pool y) (c, layout a (O.answer ⟨c.1.1, c.1.2, a⟩) x pool y) := by
  have step (b) := Moves.query (O := O) (K := K) ⟨c.1.1, c.1.2, a⟩ b
    (c.2, Sum.elim (fun i => some (x i)) (Sum.elim pool fun i => some (y i)))
  have writes := step 0
  have erases := step (O.answer ⟨c.1.1, c.1.2, a⟩)
  rw [zero_add] at writes
  rw [ZModModule.add_self] at erases
  exact ⟨writes, erases⟩

/-! ## Tests -/

open Classical in
/-- The tests on the machine have the outcomes that the program expects. -/
theorem passes_layout (h : ℤ) (kind : TestKind) (u : Form W) :
    decide ((knowledge (K ⊔ spanOf (O.held (K ⊔ span F2 (Set.range x)))) (resting σ L x h)).Passes kind (liftForm u)) =
      Program.outcome O K kind x u := by
  cases kind <;> refine decide_eq_decide.2 ?_
  · simp [Knowledge.equality_iff, Sums, layout, liftForm, combine_eq_sum, Fintype.sum_sum_type]
  rw [Knowledge.uniformity_iff]
  refine exists_congr fun f => ?_
  have outside (A : Set (Entry σ V)) :
      (∀ v ∈ K ⊔ spanOf A, f v = 0) ↔ (∀ v ∈ K, f v = 0) ∧ ∀ e ∈ A, ∀ p, f (e.word p) = 0 :=
    (sup_le_iff (c := LinearMap.ker f)).trans (and_congr_right' spanOf_le)
  rw [outside, forall_resting (P := fun i v => f v = liftForm u i) (fun _ => f.map_zero) fun _ => f.map_zero,
    and_right_comm, and_assoc]
  rfl

theorem links_record [Fintype I] {kind} {test : Stack D m → C → I → Form W} {value} {v : Word m} (h : ℤ)
    (hv : value (below k c.2.2) c.2.1.1 (fun i => Program.outcome O K kind x (test (below k c.2.2) c.2.1.1 i)) = v) :
    Links O K [some (record k kind test value)] (c, resting σ L x h) (write k v c, resting σ L x h) := by
  have step (c : FullControl σ C L D m)
      (hv : value (below k c.2.2) c.2.1.1 (fun i => Program.outcome O K kind x (test (below k c.2.2) c.2.1.1 i)) = v) :
      TestCircuit.Moves [record k kind test value] (K ⊔ spanOf (O.held (K ⊔ namedSpan (resting σ L x h))))
        (c, resting σ L x h) (write k v c, resting σ L x h) := by
    refine (TestCircuit.Moves.test _ _ _ c _).congr rfl (Prod.ext ?_ rfl)
    simp only [Sketch.known, leafAt_testAll, ← hv]
    refine congrArg (fun o => write k (value _ _ o) c) (funext fun i => ?_)
    refine (passes_layout (L := L) h _ _).symm.trans (decide_eq_decide.2 ?_)
    rw [namedSpan_resting, and_iff_right (by simp)]
  exact .single rfl (step c hv) (by simpa [write] using step (write k v c) (by simpa [write] using hv))

/-! ## Fresh words -/

section Fresh
variable {i : W} (uniform : Program.Uniform O K x (.reg i))
include uniform

/-- The oracle holds no entry for the sake of a uniform word. -/
theorem held_update_zero :
    O.held (K ⊔ span F2 (Set.range x)) = O.held (K ⊔ span F2 (Set.range (Function.update x i 0))) := by
  have split : K ⊔ span F2 (Set.range x) = K ⊔ span F2 (Set.range (Function.update x i 0)) ⊔ span F2 {x i} := by
    refine eq_of_forall_ge_iff fun U => ?_
    simp only [sup_le_iff, span_le, Set.range_subset_iff, Set.singleton_subset_iff, and_assoc, SetLike.mem_coe,
      Function.forall_update_iff x fun _ v => v ∈ U, U.zero_mem, true_and]
    refine and_congr_right' ⟨fun all => ⟨fun j _ => all j, all i⟩, fun ⟨others, own⟩ j => ?_⟩
    exact (eq_or_ne j i).elim (· ▸ own) (others j)
  obtain ⟨f, outside, words, held⟩ := uniform
  rw [split] at held ⊢
  refine Oracle.held_sup_uniform f (sup_le outside (span_le.2 (Set.range_subset_iff.2 fun j => ?_)))
    ((words i).trans (ite_eq_left rfl)) held
  by_cases same : j = i <;> simp [same, words, Form.reg_apply]

/-- After the lowest fresh word `p` has been moved to the register `i`, it may be given the name `x i`. -/
theorem links_naming (p : Pool L) : Links O K []
    (c, fun j => resting σ L (Function.update x i 0) p.position (Equiv.swap (.inr (.inl i)) (.inr (.inr (.inl p))) j))
    (c, resting σ L x (p.position + 1)) := by
  classical
  refine .nil ?_ (Prod.ext rfl (knowledge_eq_of_names fun j => ?_))
  · have swapped (z : σ.Port ⊕ Words W L → Option V) (π : Equiv.Perm _) : (namedSpan fun j => z (π j)) = namedSpan z :=
      congrArg (span F2) (Set.ext fun v => π.exists_congr_right (q := (z · = some v)))
    dsimp only
    rw [swapped, namedSpan_resting, namedSpan_resting, held_update_zero uniform]
  rcases j with j | j | q | j
  · exact .inl (by simp [Equiv.swap_apply_def, layout])
  · obtain rfl | other := eq_or_ne j i
    swap
    · exact .inl (by simp [Equiv.swap_apply_def, layout, other])
    have lift : (Form.reg (.inr (.inl j)) : Form (σ.Port ⊕ Words W L)) = liftForm (.reg j) := by
      funext l
      rcases l with _ | _ | _ <;> simp [Form.reg_apply, liftForm]
    refine .inr ⟨by simp [layout, Pool.words], ?_⟩
    dsimp only
    rw [namedSpan_resting, lift]
    exact of_decide_eq_true ((passes_layout _ _ _).trans (decide_eq_true uniform))
  · obtain rfl | other := eq_or_ne q p
    · exact .inl (by simp [layout, Pool.words])
    have fresh : p.position + 1 ≤ q.position ↔ p.position ≤ q.position :=
      (position_injective.ne other).symm.le_iff_lt.symm
    exact .inl (by simp [Equiv.swap_apply_def, layout, other, Pool.words, fresh])
  · exact .inl (by simp [Equiv.swap_apply_def, layout])

end Fresh

/-! ## Instructions -/

variable {e : X} {s : C}

theorem links_changeWords {M undo : X → Stack D m → C → W → Form W} (forward : ∀ i, x' i = combine x (M e st s i))
    (backward : ∀ i, x i = combine x' (undo e st s i)) :
    Links O K ((changeWords M undo).given e) (state σ L st (s, x) h) (state σ L st (s, x') h) := by
  rw [state_eq, state_eq]
  -- The words and their second copy go from `(x, 0)` through `(x, x')`, `(0, x')` and `(x', x')` to `(x', 0)`.
  refine .cons (links_toCopy (y' := x') fun i => (forward i).trans (zero_add _).symm) ?_
  refine .cons (links_fromCopy (x' := 0) fun i => (xor_eq_zero.2 (backward i)).symm) ?_
  exact .cons (links_fromCopy (x' := x') fun i => by simp) (links_toCopy fun i => by simp [ZModModule.add_self])

theorem links_consult {value : X → Stack D m → C → σ.Request} {argument use}
    (same : ∀ i, combine x' (argument e st s i) = combine x (argument e st s i))
    (used : ∀ i, x' i = x i +
      combine (O.answer ⟨(value e st s).1, (value e st s).2, fun j => combine x (argument e st s j)⟩) (use e st s i)) :
    Links O K ((consult value argument use).given e) (state σ L st (s, x) h) (state σ L st (s, x') h) := by
  rw [state_eq, state_eq]
  let z : Point σ V := ⟨(value e st s).1, (value e st s).2, fun j => combine x (argument e st s j)⟩
  have ask (y : W → V) (same : ∀ i, combine y (argument e st s i) = z.word i) :
      Links O K [some (request (value e)), some (toPort (argument e)), none]
        (((false, default), (s, Pool.flags L h), st), resting σ L y h)
        ((value e st s, (s, Pool.flags L h), st), layout z.word (O.answer z) y (Pool.words L h) 0) :=
    .cons ((Links.permute _ _).cast (t := ((value e st s, (s, Pool.flags L h), st), resting σ L y h)) (by simp)) <|
      .cons (links_toPort fun i => (same i).symm.trans (zero_add _).symm) links_query
  exact (ask x fun _ => rfl).append (.cons (links_fromPort used) (ask x' same).reverse)

variable [DecidableEq C] (clean : Clean k st) (room : k < D) {code : Codec (Flagged C L × Flagged C L) m}
include clean room

theorem links_changeControl {f undo : X → Stack D m → Flagged C L → Flagged C L} {r : σ.Request} {u v : Flagged C L}
    {z : σ.Port ⊕ Words W L → Option V} (forward : f e st u = v) (backward : undo e st v = u) :
    Links O K ((changeControl k code f undo).given e) ((r, u, st), z) ((r, v, st), z) :=
  (Links.cons (.permute _ _) (.cons (.permute _ _) (.permute _ _))).cast
    (by simp [clean.below, clean.slot room, code.get_put, forward, backward])

theorem links_drawWord_off {i : W} {enabled : X → Stack D m → Bool} (off : enabled e st = false) (s : C × (W → V)) :
    Links O K ((drawWord k code i enabled).given e) (state σ L st s h) (state σ L st s h) :=
  .cons ((Links.exchange _ _).cast (t := state σ L st s h) (by simp [off, state]))
    (links_changeControl clean room (by simp [off]) (by simp [off]))

theorem links_drawWord {i : W} {enabled : X → Stack D m → Bool} (active : enabled e st = true) (p : Pool L)
    (uniform : Program.Uniform O K x (.reg i)) :
    Links O K ((drawWord k code i enabled).given e) (state σ L st (s, Function.update x i 0) p.position)
      (state σ L st (s, x) (p.position + 1)) := by
  rw [state_eq, state_eq]
  have named := links_naming (c := ((false, default), (s, Pool.flags L p.position), st)) uniform p
  refine .cons ((Links.exchange _ _).cast ?_) (named.append (links_changeControl clean room ?_ ?_))
  · simp [active, lowestFresh_flags]
  · simp [active, raise_flags]
  · simp [active, lower_flags]

end QuantumIdealCipher.Machine
