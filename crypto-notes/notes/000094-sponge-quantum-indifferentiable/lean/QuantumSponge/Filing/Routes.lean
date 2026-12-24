import QuantumSponge.Filing.Find
import QuantumSponge.Filing.OffTree

/-! # When the search is right, so is the answer

Run on the table of a good database, the simulator's rule selects exactly the edge for which the query asks. This gives the
map Λ of Lemma 9.7, after which the simulator returns the database's answer with certainty. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum Iteration
open scoped Kronecker
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] {A : Type} [Zero A]

/-- The route that the simulator would take if it could read the table. -/
def trueRoute (z : Ω ⊕ X) (σ : S.paths → Option X) : Option (List M × M) :=
  S.route S.paths z (fun p => (S.extend none σ p).getD S.iv) (S.labels σ)

/-- The simulator's reading, with the oracle purified. -/
def idealReading (shown : X → A) (z : Z) : Reading S.Ideal A :=
  ⟨controlled fun f => (S.reading shown f z).unpack, fun k => (S.reading shown k.1 z).value k.2⟩

/-- Writes a table so that the simulator's unpacking on the given route shows the answer exactly. -/
def writeAnswer (z : Z) : Option (List M × M) → Matrix S.Ideal S.Table ℂ
  | none => S.writeFound (S.prim.point z) [] * (1 : Op (S.paths → Option X)) ⊗ₖ S.prim.compress z
  | some e => S.writeFound (S.prim.point z) (source (S.prim.point z) e)

variable {S} {I : Finset (Ω × X)} {z : Z} {p o : List M} {s a : X} {v : G} {e : List M × M} {k : S.Ideal} {x : S.Table}

theorem labels_file (hI : S.prim.IsDatabase I) :
    S.labels (S.file I).1 p = some v ↔ p ≠ [] ∧ ∃ s, S.Reaches I p s ∧ ¬S.Terminal p ∧ S.inner s = v := by
  simp only [labels_eq_some, file_eq_some hI]
  exact ⟨fun ⟨hp, h⟩ => ⟨ne_nil_of_mem hp, h⟩, fun ⟨ne, s, h⟩ => ⟨h.1.mem.resolve_left ne, s, h⟩⟩

theorem Good.distinct_file (hI : S.Good I) : Distinct (S.file I).1 := fun v p p' h h' => by
  obtain ⟨-, s, hs, ht, e⟩ := (labels_file hI.isDatabase).1 h
  obtain ⟨-, s', hs', ht', e'⟩ := (labels_file hI.isDatabase).1 h'
  exact hI.distinct hs' hs ht' ht (e'.trans e.symm)

/-- The search of a good table is for a reached state with the query's inner part. -/
theorem Good.trueRoute_eq_some (hI : S.Good I) : S.trueRoute (S.prim.point z) (S.file I).1 = some e ↔ S.Asks I (S.prim.point z) e := by
  have db := hI.isDatabase
  have state {p s} (hs : S.Reaches I p s) : S.stateAt p ((S.extend none (S.file I).1 p).getD S.iv) (S.inner s) = s := by
    have filed := (stateOf_file db).2 hs
    by_cases root : p = []
    · simpa [stateOf, stateAt, root] using filed
    · simp [stateAt, root, (ite_eq_right root).symm.trans filed, S.setInner_inner]
  have reached {z p} (h : S.Finds z (S.labels (S.file I).1) p) : ∃ s, S.Reaches I p s ∧ S.inner s = S.sought z := by
    by_cases initial : S.Initial z
    · rw [(ite_eq_left initial).mp h]; exact ⟨_, .nil, initial.2.symm⟩
    · exact ((labels_file db).1 ((ite_eq_right initial).mp h).1).2.imp fun _ h => ⟨h.1, h.2.2⟩
  have finds {z : Ω ⊕ X} {p s} (hs : S.Reaches I p s) (ht : ¬S.Terminal p) (e : S.inner s = S.sought z) (root : p = [] → z.isLeft) :
      S.Finds z (S.labels (S.file I).1) p := by
    by_cases initial : S.Initial z
    · exact (ite_eq_left initial).mpr (hI.distinct hs .nil ht S.not_terminal_nil (e.trans initial.2))
    · have holds := (labels_file db).2 ⟨fun nil : p = [] => initial ⟨root nil, by rw [nil, reaches_nil] at hs; rw [← e, hs]⟩, s, hs, ht, e⟩
      exact (ite_eq_right initial).mpr ⟨holds, fun p' h => .inl (hI.distinct_file _ _ _ holds h)⟩
  rw [trueRoute, route_eq_some]
  constructor
  · rintro ⟨p, found, follows⟩
    obtain ⟨s, hs, inner⟩ := reached found
    rw [← inner, state hs] at follows
    generalize S.prim.point z = point at follows
    cases point with
    | inl x => obtain ⟨rfl, input, mem⟩ := follows; exact ⟨mem, s, hs, input⟩
    | inr w => obtain ⟨rfl, rfl⟩ := follows; exact hs
  · cases point : S.prim.point z with
    | inl x =>
      rintro ⟨mem, s, hs, input⟩
      have inner : S.inner s = S.sought (.inl x) := by rw [← input]; exact (S.innerOfInput_input _ _).symm
      exact ⟨_, finds hs (S.parent_not_terminal mem) inner fun _ => rfl, by rw [← inner, state hs]; exact ⟨rfl, input, mem⟩⟩
    | inr w => exact fun hs => ⟨_, finds (z := .inr w) hs ((S.of_inverse point).1 _) rfl (by simp), rfl, state hs⟩

/-- The answer in the database is the one that the simulator computes from the state of the source. -/
theorem Asks.reply (asks : S.Asks I (S.prim.point z) e) (hI : S.prim.IsDatabase I) (mem : S.prim.entry z a ∈ I) :
    ∃ s, S.Reaches I (source (S.prim.point z) e) s ∧ S.reply S.prim.back (S.prim.point z) e s = a := by
  cases point : S.prim.point z with
  | inl x =>
    rw [point] at asks
    exact ⟨a, reaches_snoc.2 ⟨x, asks, S.prim.entry_forward point a ▸ mem⟩, rfl⟩
  | inr w =>
    rw [point] at asks
    obtain ⟨_, ⟨-, s, hs, rfl⟩, mem'⟩ := reaches_snoc.1 asks
    rw [(S.prim.entry_inverse point _ (S.input s e.2, w)).2 ⟨rfl, rfl⟩] at mem'
    exact ⟨s, hs, hI.answer_unique mem' mem⟩

/-- If the search finds the right path, the oracle has the right outer part there, and so the route is right. -/
theorem route_of_writeFound (h : S.writeFound (S.prim.point z) o k x ≠ 0) : S.routeOf z k.1 k.2 = S.trueRoute (S.prim.point z) x.1 := by
  obtain ⟨found, written⟩ := pinch_ne_zero.1 h
  refine route_congr found fun p shows holds => ?_
  obtain ⟨hp, s, filed, terminal, -⟩ := labels_eq_some.1 holds
  have cell := cell_ne_zero written ⟨p, hp⟩
  rw [filed, (extend_eq_some.1 shows).2] at cell
  obtain ⟨g, rfl⟩ := S.exists_stateAt_of_cell_ne_zero cell
  simp [extend, hp, filed, stateAt, ne_nil_of_mem hp, terminal, S.setInner_setInner]

theorem writeAnswer_none : S.writeAnswer z none k x =
    S.writeFound (S.prim.point z) [] (k.1, k.2.1, x.2) x * S.prim.compress z k.2.2 x.2 := by
  rw [writeAnswer, Matrix.mul_apply, Fintype.sum_eq_single (x.1, k.2.2)]
  · simp [writeFound, pinch, write]
  · exact fun x' ne => by_contra fun h => ne <| Prod.ext
      (by_contra fun no => left_ne_zero_of_mul (right_ne_zero_of_mul h) (one_apply_ne no))
      (private_eq (pinch_ne_zero.1 (left_ne_zero_of_mul h)).2).symm

theorem route_of_writeAnswer {r} (h : S.writeAnswer z r k x ≠ 0) : S.routeOf z k.1 k.2 = S.trueRoute (S.prim.point z) x.1 := by
  cases r with
  | none => rw [writeAnswer_none] at h; exact route_of_writeFound (k := (k.1, k.2.1, x.2)) (left_ne_zero_of_mul h)
  | some e => exact route_of_writeFound h

/-- Opening the cell of the source shows its state in the table. -/
theorem stateAt_of_openCell (route : S.trueRoute (S.prim.point z) x.1 = some e) (hp : source (S.prim.point z) e = p)
    (state : S.stateOf x.1 p = some s) (h : (S.openCell p *ᵥ fun g => S.writeFound (S.prim.point z) p (k.1, g, k.2.2) x) k.2.1 ≠ 0) :
    S.stateAt p (S.extend S.iv k.1 p) ((S.extend none k.2.1 p).getD default) = s := by
  by_cases root : p = []
  · simpa [stateOf, stateAt, root] using state
  obtain ⟨mem, filed⟩ := extend_eq_some.1 ((ite_eq_right root).symm.trans state)
  obtain ⟨p₀, found, follows⟩ := route_eq_some.1 route
  have far (p') (h : ¬Near (S.prim.point z) p₀ p') : p' ≠ p := fun eq => h (by rw [eq, ← hp]; exact follows.near)
  have masked : (fun g => S.writeFound (S.prim.point z) p (k.1, g, k.2.2) x) =
      mask (fun g => S.Finds (S.prim.point z) (S.extend none g) p₀) fun g => S.write p (k.1, g, k.2.2) x := funext fun g => by
    by_cases h : S.Finds (S.prim.point z) (S.extend none g) p₀ <;> simp [writeFound, pinch, mask, search_eq_some.2 found, search_eq_some, h]
  rw [masked, ← mask_mulVec (A := S.openCell p) (E := fun g => S.Finds (S.prim.point z) (S.extend none g) p₀)
    (F := fun g => S.Finds (S.prim.point z) (S.extend none g) p₀) fun g' g ne =>
    ⟨fun h => h.congr fun p' hp' => (S.extend_eq_of_openCell ne p' (far p' hp')).symm,
      fun h => h.congr fun p' hp' => S.extend_eq_of_openCell ne p' (far p' hp')⟩, openCell, dite_eq_left mem, onCell_eq_tensorPi] at h
  simp only [extend, dite_eq_left mem]
  exact stateAt_of_write (q := ⟨p, mem⟩) _ (ite_eq_left rfl) filed (mask_ne_zero.1 h).2

/-- After `writeAnswer`, the simulator is certain to give the answer that is in the database. -/
theorem Good.answer_certain (hI : S.Good I) (shown : X → A) (mem : S.prim.entry z a ∈ I)
    (h : ((S.idealReading shown z).unpack *ᵥ fun k => S.writeAnswer z (S.trueRoute (S.prim.point z) (S.file I).1) k (S.file I)) k ≠ 0) :
    (S.idealReading shown z).value k = shown a := by
  replace h : (switch (S.routeOf z k.1) (S.unpackOn z) *ᵥ
    fun μ => S.writeAnswer z (S.trueRoute (S.prim.point z) (S.file I).1) (k.1, μ) (S.file I)) k.2 ≠ 0 := by
    rwa [idealReading, controlled_mulVec] at h
  obtain ⟨μ, step, written⟩ := exists_ne_zero_of_mulVec_ne_zero h
  suffices S.answerOn z k.1 k.2 (S.routeOf z k.1 k.2) = some a from congrArg (Option.elim · 0 shown) this
  rw [(S.keepsKey z k.1 _ _ step).trans (route_of_writeAnswer written)]
  have stays (r μ) (hμ : S.writeAnswer z r (k.1, μ) (S.file I) ≠ 0) : S.routeOf z k.1 μ = _ := route_of_writeAnswer hμ
  rw [switch_mulVec _ (stays _)] at h
  cases route : S.trueRoute (S.prim.point z) (S.file I).1 with
  | none =>
    simp only [route, unpackOn, one_kronecker_mulVec, writeAnswer_none] at h
    replace h : (S.prim.compress z * S.prim.compress z) k.2.2 (S.file I).2 ≠ 0 :=
      right_ne_zero_of_mul ((congrFun (mulVec_smul (S.prim.compress z) (_ : ℂ) fun U =>
        S.prim.compress z U (S.file I).2) _).symm.trans_ne h)
    rw [S.prim.compress_mul_self] at h
    rw [answerOn, (by_contra fun ne => h (one_apply_ne ne) : k.2.2 = (S.file I).2),
      (hI.isDatabase.mono (file_subset (S := S))).lookup_eq_some]
    exact mem_file.2 ⟨mem, Off.not_onTree ⟨hI, fun e asks => by cases route.symm.trans (hI.trueRoute_eq_some.2 asks)⟩ mem⟩
  | some e =>
    simp only [route, unpackOn, kronecker_one_mulVec, writeAnswer] at h
    obtain ⟨s, hs, rfl⟩ := (hI.trueRoute_eq_some.1 route).reply hI.isDatabase mem
    simp only [answerOn, stateAt_of_openCell route rfl ((stateOf_file hI.isDatabase).2 hs) h]

end QuantumSponge.Setting
