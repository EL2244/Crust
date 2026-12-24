import MappingClasses.Compute.Presented

/-!
# The table of a lift

A lift gives only finitely many shapes to the Farey triangles, and an automaton that reads the path to a triangle tells
which shape it gets. We call the automaton with its shapes a *table*. It determines the lift: to apply the lift to a
cusp, walk to the cusp and lay the shapes side by side (`Table.eval`).

The states of the smallest table are the cosets of the subgroup that the lift keeps. With its states in a standard
order, this table depends on the lift alone. It can be found however the lift is presented (`Presented.ptime_table`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Compressed

/-- An automaton that reads words in the generators of the modular group, with a triple of cusps for each state. -/
structure Table where
  size : ℕ
  start : Fin size
  step : Fin size → Bool → Fin size
  image : Fin size → Cusp × Cusp × Cusp

instance : Coded Table :=
  .comap (fun M => (⟨M.size, M.start, M.step, M.image⟩ :
    Σ n, Fin n × (Fin n → Bool → Fin n) × (Fin n → Cusp × Cusp × Cusp)))
      fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- One can find a word in the generators that takes `∞` to a given cusp. -/
theorem canFind_spelling : CanFind (fun _ : Cusp => True) fun x (w : Word Bool) => spell w.toList ⊤ = x :=
  let ⟨_, ⟨w, hw, eq⟩, top⟩ := exists_spelled (PTime.self (α := Cusp))
  ⟨w, hw.polyTime, fun x _ => show spell _ ⊤ = x from eq x ▸ top x⟩

namespace Table

variable (M : Table)

/-- The member of the modular group that lays the triple of the next state beside that of the state `i` if the letter
`g` is a reversal, and on top of it if `g` is a rotation. -/
def transition (i : Fin M.size) (g : Bool) : Perm Cusp :=
  carry ((M.image (M.step i g)).1, (M.image (M.step i g)).2.1)
    ((M.image i).2.1, if g then (M.image i).1 else (M.image i).2.2)

/-- The first corner of the triple at the end of a word, when it has been laid in its place. -/
def along (i : Fin M.size) (w : Word Bool) : Cusp :=
  ((w.transduce M.step (fun i g => ⟨[(i.val, g)]⟩) i).toList.map fun p =>
    M.transition (if h : p.1 < M.size then ⟨p.1, h⟩ else M.start) p.2).prod (M.image (w.foldl M.step i)).1

/-- The map of the cusps that a table stands for. -/
def eval (x : Cusp) : Cusp := M.along M.start (canFind_spelling.run x)

/-- On reading a word for `γ`, the automaton reaches `state γ`. The triple of that state has the shape that `f` gives to
the triangle there. -/
structure Describes (f : Cusp → Cusp) (state : Perm Cusp → Fin M.size) : Prop where
  injective : Function.Injective f
  one : state 1 = M.start
  mul : ∀ γ ∈ modular, ∀ g, state (γ * generator g) = M.step (state γ) g
  congruent : ∀ γ ∈ modular, Congruent (M.image (state γ)) (shape f γ)

variable {M} {f : Cusp → Cusp} {state : Perm Cusp → Fin M.size} {γ μ : Perm Cusp}

/-- The member `μ` of the modular group lays the triple of the state `i` on the image of the triangle at `γ`. -/
def Lays (M : Table) (f : Cusp → Cusp) (μ : Perm Cusp) (i : Fin M.size) (γ : Perm Cusp) : Prop :=
  μ ∈ modular ∧ μ (M.image i).1 = f (γ ⊤) ∧ μ (M.image i).2.1 = f (γ 0) ∧ μ (M.image i).2.2 = f (γ 1)

theorem Describes.lays_step (h : M.Describes f state) (hγ : γ ∈ modular) (lays : M.Lays f μ (state γ) γ) (g : Bool) :
    M.Lays f (μ * M.transition (state γ) g) (state (γ * generator g)) (γ * generator g) := by
  have mem := mul_mem hγ (generator_mem g)
  obtain ⟨ν, next : M.Lays f ν _ _⟩ := h.congruent _ mem
  rwa [transition, ← h.mul γ hγ, carry_eq (mul_mem (inv_mem lays.1) next.1), mul_inv_cancel_left]
  · exact fun eq => h.injective.ne (farey_base.map mem).ne (next.2.1.symm.trans ((congrArg ν eq).trans next.2.2.1))
  all_goals exact μ.injective (by obtain ⟨-, next⟩ := next; cases g <;> simp_all [generator, lays.2])

/-- A table determines its map, up to the position of the first triangle. -/
theorem Describes.apply_eval (h : M.Describes f state) (lays : M.Lays f μ M.start 1) (x : Cusp) :
    μ (M.eval x) = f x := by
  suffices ∀ (l : List Bool) (γ μ), γ ∈ modular → M.Lays f μ (state γ) γ →
      μ (M.along (state γ) ⟨l⟩) = f (γ (spell l ⊤)) by
    simpa [eval, h.one, canFind_spelling.spec x trivial] using
      this (canFind_spelling.run x).toList 1 μ (one_mem _) (h.one ▸ lays)
  intro l
  induction l with
  | nil => exact fun _ _ _ lays => lays.2.1
  | cons g l ih =>
    intro γ μ hγ lays
    simpa [along, transduce, h.mul γ hγ] using ih _ _ (mul_mem hγ (generator_mem g)) (h.lays_step hγ lays g)

theorem Describes.eval_eq (h : M.Describes f state) (base : M.image M.start = shape f 1) : M.eval = f :=
  funext (h.apply_eval (μ := 1) ⟨one_mem _, by simp [base, shape]⟩)

/-- Edges with the same state see the same shapes all around them. -/
theorem Describes.colors (h : M.Describes f state) : Colors (keeps f) M.size fun E => state (ofEdge E.1 E.2) := by
  refine ⟨fun _ => Fin.is_lt _, fun γ hγ δ hδ eq => ?_⟩
  simp only [modular.ofEdge_eq hγ, modular.ofEdge_eq hδ, Fin.val_inj] at eq
  obtain ⟨μ, hμ, moves⟩ := exists_eq_of_congruent (g := f ∘ γ) (h.injective.comp δ.injective) fun β hβ => by
    have same : state (γ * β) = state (δ * β) :=
      modular_induction (P := fun β => state (γ * β) = state (δ * β)) eq (fun β hβ g ih => by
        simp only [← mul_assoc, h.mul _ (mul_mem hγ hβ), h.mul _ (mul_mem hδ hβ), ih]) hβ
    exact (h.congruent _ (mul_mem hδ hβ)).symm.trans (same ▸ h.congruent _ (mul_mem hγ hβ))
  exact ⟨mul_mem hγ (inv_mem hδ), μ, hμ, fun x => by simpa using (moves (δ⁻¹ x)).symm⟩

variable {A : Type} {e : A → Tree} {M : A → Table}

@[ptime] theorem ptime_eval {x : A → Cusp} (hM : PTime e M) (hx : PTime e x) : PTime e fun a => (M a).eval (x a) :=
  (Spelled.prod (by polytime) (by polytime)).apply (by polytime)

/-- A table presents its map, with the states as colours. -/
theorem presented {f : A → Cusp → Cusp} (hM : PTime e M)
    (h : ∀ a, ∃ state, (M a).Describes (f a) state ∧ (M a).image (M a).start = shape (f a) 1) : Presented e f := by
  choose state h base using h
  obtain ⟨w, hw, eq⟩ : Spelled (ext e fun _ => Chord) fun p => ofEdge p.2.1 p.2.2 := by polytime
  refine ⟨fun a => (h a).injective, (ptime_eval hM.weaken .var).congr fun p => by rw [(h p.1).eval_eq (base _)], _, _,
    by polytime, .congr (f := fun p => ((w p).foldl (M p.1).step (M p.1).start).val) (by polytime) fun p => ?_,
    fun a => (h a).colors⟩
  rw [eq, ← (h p.1).one, Word.foldl, ← foldl_spell (h p.1).mul (one_mem _), one_mul]

end Table

/-! ## The smallest table -/

variable {f : Cusp → Cusp} {n : ℕ} {c : Chord → ℕ} {W : List (List Bool)} {γ : Perm Cusp}

/-- The two words lie in the same coset of the subgroup that `f` keeps. Then `f` looks the same from their ends. -/
def Alike (f : Cusp → Cusp) (u v : List Bool) : Prop := spell u * (spell v)⁻¹ ∈ keeps f

open Classical in
/-- The first of the words `[] :: W` from whose end the map looks as it does from `γ`. -/
def stateOf (f : Cusp → Cusp) (W : List (List Bool)) (γ : Perm Cusp) : Fin (W.length + 1) :=
  ⟨min (([] :: W).findIdx fun u => γ * (spell u)⁻¹ ∈ keeps f) W.length, by omega⟩

/-- The table that has a state for each of the words `[] :: W`. -/
def tableOn (f : Cusp → Cusp) (W : List (List Bool)) : Table where
  size := W.length + 1
  start := stateOf f W 1
  step i g := stateOf f W (spell (([] :: W).getD i []) * generator g)
  image i := shape f (spell (([] :: W).getD i []))

open Classical in
/-- The smallest table of a map. -/
@[irreducible] def table (f : Cusp → Cusp) : Table :=
  tableOn f (transversal (Alike f) (Classical.epsilon fun n => fresh (Alike f) (transversal (Alike f) n) = []))

theorem Colors.fresh_alike (h : Colors (keeps f) n c) : fresh (Alike f) (transversal (Alike f) n) = [] :=
  fresh_transversal (fun _ => h.lt _) fun u v => h.mem _ (spell_mem u) _ (spell_mem v)

theorem Colors.table_eq (h : Colors (keeps f) n c) : table f = tableOn f (transversal (Alike f) n) := by
  have done := Classical.epsilon_spec (p := fun n => fresh (Alike f) (transversal (Alike f) n) = []) ⟨n, h.fresh_alike⟩
  rw [table, ← transversal_of_le done (le_max_left _ n), transversal_of_le h.fresh_alike (le_max_right _ n)]

/-- The smallest table describes the map, and each of its states is reached. -/
theorem Colors.describes (h : Colors (keeps f) n c) (injective : Function.Injective f) :
    ∃ state, (table f).Describes f state ∧ (table f).image (table f).start = shape f 1 ∧
      ∀ i, ∃ γ ∈ modular, state γ = i := by
  classical
  rw [h.table_eq]
  have done := h.fresh_alike
  have distinct := List.pairwise_iff_getElem.1 (pairwise_transversal (r := Alike f) n)
  generalize transversal (Alike f) n = W at done distinct
  have found {γ : Perm Cusp} (hγ : γ ∈ modular) : γ * (spell (([] :: W).getD (stateOf f W γ) []))⁻¹ ∈ keeps f := by
    obtain ⟨u, hu, mem⟩ := exists_representative (H := keeps f) done (fun _ _ => id) hγ
    have lt := List.findIdx_lt_length_of_exists (p := fun u => γ * (spell u)⁻¹ ∈ keeps f) ⟨u, hu, decide_eq_true mem⟩
    simp only [stateOf, min_eq_left (Nat.le_of_lt_succ lt), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    exact of_decide_eq_true (List.findIdx_getElem (w := lt))
  have same {γ δ : Perm Cusp} (mem : γ * δ⁻¹ ∈ keeps f) : stateOf f W γ = stateOf f W δ := by
    have (u : List Bool) : γ * (spell u)⁻¹ ∈ keeps f ↔ δ * (spell u)⁻¹ ∈ keeps f := by
      simpa [mul_assoc] using mul_mem_cancel_left (y := δ * (spell u)⁻¹) mem
    simp only [stateOf, this]
  refine ⟨stateOf f W, ⟨injective, rfl, fun γ hγ g => same (by simpa [mul_assoc] using found hγ),
    fun γ hγ => congruent_shape (found hγ)⟩, by simp [tableOn, stateOf, List.findIdx_cons], fun i => ?_⟩
  refine ⟨spell (([] :: W)[i.val]'i.2), spell_mem _, Fin.ext ?_⟩
  simp only [stateOf]
  rw [(List.findIdx_eq (xs := [] :: W) i.2).2 ⟨by simp, fun j lt => decide_eq_false (distinct j i _ _ lt)⟩]
  exact min_eq_left (Nat.le_of_lt_succ i.2)

/-- The smallest table of a presented map can be computed. -/
theorem Presented.ptime_table {A : Type} {e : A → Tree} {f : A → Cusp → Cusp} (h : Presented e f) :
    PTime e fun a => table (f a) := by
  obtain ⟨n, c, hn, -, colors⟩ := h.colors
  have alike : PDec (ext e fun _ => List Bool × List Bool) fun p => Alike (f p.1) p.2.1 p.2.2 :=
    (h.pull _ ptree_ext).pdec_mem_keeps (by polytime)
  suffices ∀ W : A → List (List Bool), PTime e W → PTime e fun a => tableOn (f a) (W a) from
    (this _ (ptime_transversal alike hn)).congr fun a => (colors a).table_eq
  intro W hW
  have test : PDec (ext e fun _ => List Bool × List Bool) fun p =>
      spell p.2.1 * (spell p.2.2)⁻¹ ∈ keeps (f p.1) := alike
  have state : PTime (ext e fun _ => List Bool) fun p => stateOf (f p.1) (W p.1) (spell p.2) := by polytime
  have apply := h.ptime
  refine .congr (f := fun a => ⟨(W a).length + 1, stateOf (f a) (W a) (spell []),
      fun i g => stateOf (f a) (W a) (spell (([] :: W a).getD i [] ++ [g])),
      fun i => shape (f a) (spell (([] :: W a).getD i []))⟩)
    (by polytime [Spelled.apply]) (by simp [tableOn])

end Compressed

end MappingClasses
