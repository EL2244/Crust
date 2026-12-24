import QuantumIdealCipher.Chains.LeastMembers

/-! # Every reduced database is the real table of some generic round functions

The rest of this folder assumes generic round functions. This file constructs them, as the free structure that a given
database presents. Take all terms built from the words of the database by XOR and the round functions, and identify two
terms if they are equal for all round functions of which the database is true.

To avoid a quotient, we represent a term by the list of all the bits that can be observed of it in any model. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V₀ V : Type} [AddCommGroup V₀] [Module F2 V₀]

/-- The round point with the word `v`. -/
def roundPoint (back : Bool) (tag : net.roundShape.Tag) (v : V) : Point net.roundShape V := ⟨back, tag, fun _ => v⟩

theorem roundPoint_eq (z : Point net.roundShape V) : roundPoint z.back z.tag (z.word (.inr 0)) = z := by
  refine Point.ext rfl rfl (funext ?_)
  rintro (l | l)
  exacts [l.elim0, Subsingleton.elim 0 l ▸ rfl]

variable [AddCommGroup V] [Module F2 V]

/-- A database stays reduced under a substitution that keeps its entries distinct. -/
theorem Reduced.image {σ : Shape} {K : Submodule F2 V₀} {D : Set (Entry σ V₀)} (reduced : Reduced K D)
    {ι : V₀ →ₗ[F2] V} (injective : Set.InjOn (Entry.map ι) D) : Reduced (K.map ι) (Entry.map ι '' D) := by
  rintro _ ⟨e, he, rfl⟩ ⟨back, free⟩
  refine reduced e he ⟨back, fun l => ?_⟩
  obtain ⟨f, known, one, zero⟩ := free l
  refine ⟨f.comp ι, fun v hv => known _ (Submodule.mem_map_of_mem hv), one, fun e' he' p other => ?_⟩
  refine zero _ ⟨e', he', rfl⟩ p fun same => other ?_
  obtain ⟨entry, part⟩ := Prod.mk.inj same
  rw [injective he' he entry, part]

namespace FreeModel

/-! ## Terms and models -/

/-- The expressions built from the words in `U` by XOR and the round functions. -/
inductive Term (net : Network) (U : Submodule F2 V₀) : Type
  | word (u : U)
  | add (s t : Term net U)
  | answer (back : Bool) (tag : net.roundShape.Tag) (t : Term net U)

/-- Round functions on some space, and a substitution that makes the entries of `D` true of them. -/
structure Model (D : Set (net.Round V₀)) : Type 1 where
  {V : Type} [group : AddCommGroup V] [module : Module F2 V]
  F : Oracle net.roundShape V
  φ : V₀ →ₗ[F2] V
  holds : ∀ w ∈ D, w.map φ ∈ F.entries

attribute [instance] Model.group Model.module

variable {U : Submodule F2 V₀} {D : Set (net.Round V₀)}

/-- The value of a term in a model. -/
def Model.eval (M : Model D) : Term net U → M.V
  | .word u => M.φ u
  | .add s t => M.eval s + M.eval t
  | .answer back tag t => M.F.answer (roundPoint back tag (M.eval t)) 0

/-! ## The space of terms -/

/-- One bit of the value of each term in some model. -/
abbrev Observation (U : Submodule F2 V₀) (D : Set (net.Round V₀)) : Type :=
  {g : Term net U → F2 // ∃ (M : Model D) (f : M.V →ₗ[F2] F2), g = fun t => f (M.eval t)}

theorem Observation.zero (g : Observation U D) : g.1 (.word 0) = 0 := by
  obtain ⟨_, M, f, rfl⟩ := g
  simp [Model.eval]

theorem Observation.add (g : Observation U D) (s t : Term net U) : g.1 (.add s t) = g.1 s + g.1 t := by
  obtain ⟨_, M, f, rfl⟩ := g
  exact f.map_add _ _

/-- The terms, each represented by all that can be observed of it. -/
def space (U : Submodule F2 V₀) (D : Set (net.Round V₀)) : Submodule F2 (Observation U D → F2) where
  carrier := {v | ∃ t, ∀ g : Observation U D, g.1 t = v g}
  zero_mem' := ⟨_, Observation.zero⟩
  add_mem' := fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨.add s t, fun g => by rw [Observation.add, hs, ht, Pi.add_apply]⟩
  smul_mem' c v hv := by
    rcases F2.eq_zero_or_one c with rfl | rfl
    · rw [zero_smul]
      exact ⟨_, Observation.zero⟩
    · rwa [one_smul]

/-- The word that a term denotes. -/
def ofTerm (D : Set (net.Round V₀)) (t : Term net U) : space U D := ⟨fun g => g.1 t, t, fun _ => rfl⟩

/-- Some term that denotes a word. -/
def toTerm (v : space U D) : Term net U := Classical.choose v.2

theorem ofTerm_toTerm (v : space U D) : ofTerm D (toTerm v) = v := Subtype.ext (funext (Classical.choose_spec v.2))

theorem ofTerm_add (s t : Term net U) : ofTerm D (.add s t) = ofTerm D s + ofTerm D t :=
  Subtype.ext (funext fun g => Observation.add g s t)

/-- Two terms denote the same word exactly if they have the same value in every model. -/
theorem ofTerm_eq_iff {s t : Term net U} : ofTerm D s = ofTerm D t ↔ ∀ M : Model D, M.eval s = M.eval t := by
  refine ⟨fun h M => Module.eval_apply_injective F2 (LinearMap.ext fun f => ?_), fun h => Subtype.ext (funext ?_)⟩
  · exact congrFun (congrArg Subtype.val h) ⟨_, M, f, rfl⟩
  · rintro ⟨_, M, f, rfl⟩
    exact congrArg f (h M)

theorem Model.eval_toTerm (M : Model D) (t : Term net U) : M.eval (toTerm (ofTerm D t)) = M.eval t :=
  ofTerm_eq_iff.1 (ofTerm_toTerm _) M

/-- The value of a word in a model. -/
def Model.value (M : Model D) : space U D →ₗ[F2] M.V :=
  AddMonoidHom.toZModLinearMap 2 <| .mk' (fun v => M.eval (toTerm v)) fun u v => by
    simpa only [ofTerm_add, ofTerm_toTerm, Model.eval] using M.eval_toTerm (.add (toTerm u) (toTerm v))

theorem eq_of_values {u v : space U D} (h : ∀ M : Model D, M.value u = M.value v) : u = v := by
  rw [← ofTerm_toTerm u, ← ofTerm_toTerm v]
  exact ofTerm_eq_iff.2 h

/-! ## Its round functions -/

/-- The answer at a point is the term that says so. -/
def answer (z : Point net.roundShape (space U D)) : space U D :=
  ofTerm D (.answer z.back z.tag (toTerm (z.word (.inr 0))))

theorem Model.value_answer (M : Model D) (z : Point net.roundShape (space U D)) (l : Fin 1) :
    M.value (answer z) = M.F.answer (z.map M.value) l := by
  rw [← roundPoint_eq (z.map _), Subsingleton.elim l 0]
  exact M.eval_toTerm _

theorem Model.value_entry (M : Model D) (z : Point net.roundShape (space U D)) :
    (z.entry fun _ => answer z).map M.value ∈ M.F.entries := by
  rw [Point.map_entry, funext (M.value_answer z)]
  exact M.F.entryAt_mem _

/-- The round functions on terms. Forward and backward queries agree, because they do in every model. -/
def oracle (U : Submodule F2 V₀) (D : Set (net.Round V₀)) : Oracle net.roundShape (space U D) where
  answer z _ := answer z
  consistent z back := by
    refine funext fun l => eq_of_values fun M => ?_
    rw [M.value_answer _ l, Entry.map_point, Oracle.answer_point (M.value_entry z)]
    rfl

/-! ## The database presents them -/

/-- The map takes each word of `U` to the term that names it. -/
def Names (ι : V₀ →ₗ[F2] space U D) : Prop := ∀ u : U, ι u = ofTerm D (.word u)

theorem exists_names (U : Submodule F2 V₀) (D : Set (net.Round V₀)) : ∃ ι : V₀ →ₗ[F2] space U D, Names ι := by
  obtain ⟨π, retracts⟩ := LinearMap.exists_extend (LinearMap.id : U →ₗ[F2] U)
  have add (u v : U) : ofTerm D (.word (u + v)) = ofTerm D (.word u) + ofTerm D (.word v) := by
    rw [← ofTerm_add]
    exact ofTerm_eq_iff.2 fun M => M.φ.map_add u.1 v.1
  exact ⟨((AddMonoidHom.mk' (fun u : U => ofTerm D (.word u)) add).toZModLinearMap 2).comp π,
    fun u => congrArg (fun u => ofTerm D (.word u)) (LinearMap.congr_fun retracts u)⟩

namespace Names
variable {ι : V₀ →ₗ[F2] space U D}

theorem value (h : Names ι) (M : Model D) {u : V₀} (hu : u ∈ U) : M.value (ι u) = M.φ u := by
  rw [h ⟨u, hu⟩]
  exact M.eval_toTerm _

/-- The entries of the database are true, because they are in every model. -/
theorem map_mem (h : Names ι) {w : net.Round V₀} (hw : w ∈ D) (inside : w.In U) : w.map ι ∈ (oracle U D).entries := by
  refine (w.map ι).point_entry false ▸ Oracle.entry_mem_iff.2 (funext fun l => eq_of_values fun M => ?_)
  have same : (w.map ι).map M.value = w.map M.φ := Entry.ext rfl (funext fun p => h.value M (inside p))
  have holds : (w.map ι).map M.value ∈ M.F.entries := same ▸ M.holds w hw
  exact (M.value_answer _ l).trans (congrFun (Oracle.answer_point holds false) l)

/-- Every word can be computed from those of `U`, by following its term. -/
theorem generates (h : Names ι) {W : Submodule F2 (space U D)} (le : U.map ι ≤ W) (closed : reach (oracle U D) W ≤ W)
    (t : Term net U) : ofTerm D t ∈ W := by
  induction t with
  | word u => exact le ⟨u, u.2, h u⟩
  | add s t hs ht => exact ofTerm_add (D := D) s t ▸ W.add_mem hs ht
  | answer back tag t ht =>
    let z := roundPoint back tag (ofTerm D t)
    have point : (((oracle U D).entryAt z).point z.back).In W := ((oracle U D).entryAt_matches z).symm ▸ fun _ => ht
    have known : ((oracle U D).entryAt z).In W := (in_reach_of_point ((oracle U D).entryAt_mem z) point).mono closed
    have same : answer z = ofTerm D (.answer back tag t) :=
      ofTerm_eq_iff.2 fun M => congrArg (fun v => M.F.answer (roundPoint back tag v) 0) (M.eval_toTerm t)
    exact same ▸ Oracle.learn_le le_rfl known (Oracle.answer_mem_learn 0)

theorem presents (h : Names ι) (fg : U.FG) (inside : ∀ w ∈ D, w.In U) :
    (Database.mk (U.map ι) (Entry.map ι '' D) ∅).Presents (oracle U D) where
  fg := fg.map ι
  rounds_mem := fun _ ⟨w, hw, same⟩ => same ▸ h.map_mem hw (inside w hw)
  rounds_in := fun _ ⟨w, hw, same⟩ => same ▸ fun p => Submodule.mem_map_of_mem (inside w hw p)
  ciphers_mem := Set.empty_subset _
  ciphers_in _ he := he.elim
  generates _ le closed v := ofTerm_toTerm v ▸ h.generates le closed (toTerm v)
  universal V' _ _ F' φ holds := by
    let M : Model D := ⟨F', φ.comp ι, fun w hw => holds.rounds _ ⟨w, hw, rfl⟩⟩
    exact ⟨M.value, fun _ ⟨u, hu, same⟩ => same ▸ h.value M hu, fun _ ⟨z, same⟩ => same ▸ M.value_entry z⟩

end Names
end FreeModel

open FreeModel in
/-- A reduced database is the real table of generic round functions on a larger space. The subspace `U` is embedded in
that space. -/
theorem exists_generic {K U : Submodule F2 V₀} {D : Set (net.Round V₀)} (fg : U.FG) (hK : K ≤ U)
    (inside : ∀ w ∈ D, w.In U) (database : ∀ w ∈ D, ∀ w' ∈ D, ∀ back, w.point back = w'.point back → w = w')
    (reduced : Reduced K D) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F2 V) (ι : V₀ →ₗ[F2] V) (F : Oracle net.roundShape V),
      Set.InjOn ι U ∧ Generic F ∧ F.held (K.map ι) = Entry.map ι '' D := by
  obtain ⟨ι, names⟩ := exists_names U D
  have presents := names.presents fg inside
  -- The database has a model on its own space, so different words of `U` have different names.
  have injective {u v} (hu : u ∈ U) (hv : v ∈ U) (same : ι u = ι v) : u = v := by
    obtain ⟨F₀, holds⟩ := Oracle.exists_extension ((finite_in fg).subset inside) database
    let M : Model D := ⟨F₀, .id, holds⟩
    exact (names.value M hu).symm.trans (same ▸ names.value M hv)
  have stillReduced : Reduced (K.map ι) (Entry.map ι '' D) := by
    refine reduced.image fun w hw w' hw' same => ?_
    obtain ⟨tag, words⟩ := Entry.ext_iff.1 same
    exact Entry.ext tag (funext fun p => injective (inside w hw p) (inside w' hw' p) (congrFun words p))
  have held : (oracle U D).held (K.map ι) = Entry.map ι '' D := Set.Subset.antisymm
    (Database.Admissible.held_subset ⟨presents, fun _ he => he.elim⟩ (fun _ he => he.elim) (Submodule.map_mono hK))
    (Oracle.subset_held presents.rounds_mem (presents.finiteIn ⊥).rounds stillReduced)
  exact ⟨_, _, _, ι, oracle U D, fun _ hu _ hv => injective hu hv, ⟨_, presents, rfl⟩, held⟩

end QuantumIdealCipher
