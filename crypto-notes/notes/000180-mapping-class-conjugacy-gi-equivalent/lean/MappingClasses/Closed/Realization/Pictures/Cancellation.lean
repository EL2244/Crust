import Shared.Algebra.Groups.ReducedWords
import MappingClasses.Closed.Realization.Defs

/-!
# The picture of a map from a surface to a graph

Take a solution of `∏ xⱼ ∏ [aᵢ, bᵢ] = 1` in a free group, in which each `xⱼ` is conjugate to a given word. This is a map
from a surface with boundary to a graph, and we say that the surface *spans* the given words. The preimages of the
midpoints of the edges are arcs that join the letters of the boundary words in pairs. They form the *picture* of the
map.

We find the arcs by colouring the letters: two letters that cancel get one colour, and so do the two occurrences of each
letter of a variable. The result is a solution in the free group on the coloured letters, in which no coloured letter
occurs twice with the same sign on the boundary.
-/

noncomputable section

namespace MappingClasses

open FreeGroup hiding map_one map_mul map_inv
open Orbifold

namespace Pictures

variable {α ι κ V G H : Type} [Group G] [Group H]

/-- The product `f 0 * ⋯ * f (n - 1)`. -/
def spell (n : ℕ) (f : ℕ → G) : G := ((List.range n).map f).prod

@[simp] theorem spell_zero (f : ℕ → G) : spell 0 f = 1 := rfl

theorem spell_succ (n : ℕ) (f : ℕ → G) : spell (n + 1) f = spell n f * f n := List.prod_range_succ f n

theorem spell_congr {n : ℕ} {f g : ℕ → G} (h : ∀ m < n, f m = g m) : spell n f = spell n g :=
  congrArg List.prod (List.map_congr_left fun m hm => h m (List.mem_range.1 hm))

theorem map_spell (φ : G →* H) (n : ℕ) (f : ℕ → G) : φ (spell n f) = spell n fun m => φ (f m) := by
  simp [spell, map_list_prod, Function.comp_def]

theorem spell_mk (n : ℕ) (ℓ : ℕ → α × Bool) : (spell n fun m => mk [ℓ m]) = mk ((List.range n).map ℓ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spell_succ, ih, mul_mk, List.range_succ, List.map_append, List.map_singleton]

/-- A path, forwards or backwards. -/
def orient (forwards : Bool) (g : G) : G := cond forwards g g⁻¹

theorem map_orient (φ : G →* H) (b : Bool) (g : G) : φ (orient b g) = orient b (φ g) := by cases b <;> simp [orient]

/-- A letter, forwards or backwards. -/
def signed (forwards : Bool) (l : α × Bool) : α × Bool := (l.1, l.2 == forwards)

/-- A coloured letter. -/
def paint (c : κ) (l : α × Bool) : (α × κ) × Bool := ((l.1, c), l.2)

private theorem exists_adjacent (ℓ : ι → α × Bool) (Ω : List ι) (h : ¬ FreeGroup.IsReduced (Ω.map ℓ)) :
    ∃ u p q v, Ω = u ++ p :: q :: v ∧ ℓ q = ((ℓ p).1, !(ℓ p).2) := by
  rw [FreeGroup.IsReduced, List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons] at h
  push Not at h
  obtain ⟨p, q, u, v, eq, same, differ⟩ := h
  exact ⟨u, p, q, v, eq, Prod.ext same.symm (Bool.eq_not.2 differ.symm)⟩

/-- A trivial word stays trivial when each pair of letters that cancel gets a colour of its own. -/
private theorem exists_pairing (ℓ : ι → α × Bool) (Ω : List ι) (nodup : Ω.Nodup) (h : mk (Ω.map ℓ) = 1) :
    ∃ c : ι → ι, mk (Ω.map fun p => paint (c p) (ℓ p)) = 1 ∧ (∀ p q, c p = c q → ℓ p = ℓ q → p = q) ∧
      ∀ p, c p = p ∨ p ∈ Ω ∧ c p ∈ Ω := by
  classical
  by_cases reduced : IsReduced (Ω.map ℓ)
  · rw [List.map_eq_nil_iff.1 (reduced.eq_of_mk_eq .nil h)]
    exact ⟨id, rfl, fun _ _ h _ => h, fun _ => .inl rfl⟩
  obtain ⟨u, p, q, v, eq, cancel⟩ := exists_adjacent ℓ Ω reduced
  have shorter : (u ++ v).length < Ω.length := by simp [eq]
  obtain ⟨rest, hp, hq, ne⟩ : (u ++ v).Nodup ∧ p ∉ u ++ v ∧ q ∉ u ++ v ∧ p ≠ q := by grind
  obtain ⟨c, trivial, injective, inside⟩ := exists_pairing ℓ (u ++ v) rest <| by
    rw [← h, eq]
    simp only [List.map_append, List.map_cons, cancel]
    exact (mk_cancel ..).symm
  have own : c p = p := (inside p).resolve_right fun h => hp h.1
  have only (x) (h : c x = p) : x = p := by grind
  refine ⟨fun x => if x = q then p else c x, ?_, fun x y => ?_, fun x => ?_⟩
  · rw [← trivial, List.map_congr_left (l := u ++ v) (g := fun x => paint (if x = q then p else c x) (ℓ x))
      fun x hx => by rw [ite_eq_right (ne_of_mem_of_not_mem hx hq)], eq]
    simp only [List.map_append, List.map_cons, cancel, ite_eq_right ne, ite_true, own]
    exact mk_cancel ..
  · have : ℓ p ≠ ℓ q := fun h => by simpa using congrArg Prod.snd (h.trans cancel)
    grind
  · have := inside x
    grind
termination_by Ω.length

private theorem evalWord_letters (ℓ : ι → α × Bool) (Ω : List (ι × Bool)) :
    evalWord (fun s => mk [ℓ s]) Ω = mk (Ω.map fun p => signed p.2 (ℓ p.1)) := by
  induction Ω with
  | nil => rfl
  | cons p Ω ih => obtain ⟨s, _ | _⟩ := p <;> simp [ih, signed, mul_mk, inv_mk, invRev]

/-- The variable of the letter `p` occurs in the word only with this sign. -/
private def Unpaired (R : List (V × Bool)) (p : V × Bool) : Prop := p ∈ R ∧ (p.1, !p.2) ∉ R

/-- The colouring of a quadratic equation that is solved by single letters. We merge the colours of the two occurrences
of one variable at a time. -/
private theorem exists_colouring_of_letters {Ω : List (ι × Bool)} (nodup : Ω.Nodup) (ℓ : ι → α × Bool)
    (h : evalWord (fun s => mk [ℓ s]) Ω = 1) :
    ∃ c : ι → ι × Bool, evalWord (fun s => mk [paint (c s) (ℓ s)]) Ω = 1 ∧
      ∀ p q, Unpaired Ω p → Unpaired Ω q → c p.1 = c q.1 → signed p.2 (ℓ p.1) = signed q.2 (ℓ q.1) → p = q := by
  classical
  have merge (J : List ι) : ∃ c : ι × Bool → ι × Bool, mk (Ω.map fun p => paint (c p) (signed p.2 (ℓ p.1))) = 1 ∧
      (∀ s ∈ J, c (s, true) = c (s, false)) ∧
      ∀ p q, p.1 ∉ J → q.1 ∉ J → c p = c q → signed p.2 (ℓ p.1) = signed q.2 (ℓ q.1) → p = q := by
    induction J with
    | nil =>
      obtain ⟨c, trivial, injective, -⟩ := exists_pairing _ Ω nodup (evalWord_letters ℓ Ω ▸ h)
      exact ⟨c, trivial, nofun, fun p q _ _ => injective p q⟩
    | cons s J ih =>
      obtain ⟨c, trivial, same, injective⟩ := ih
      by_cases old : s ∈ J
      · exact ⟨c, trivial, by grind, fun p q hp hq => injective p q (by grind) (by grind)⟩
      let r (a : α) (k : ι × Bool) := if a = (ℓ s).1 ∧ k = c (s, false) then c (s, true) else k
      have apart (p q) (hp : p.1 ∉ s :: J) (hq : q.1 ∉ s :: J) (letter : signed p.2 (ℓ p.1) = signed q.2 (ℓ q.1))
          (edge : (ℓ p.1).1 = (ℓ s).1) (first : c p = c (s, false)) : c q ≠ c (s, true) := fun second => by
        obtain eq | eq : signed p.2 (ℓ p.1) = signed false (ℓ s) ∨ signed p.2 (ℓ p.1) = signed true (ℓ s) := by
          simp only [signed, edge]
          cases (ℓ p.1).2 == p.2 <;> cases (ℓ s).2 <;> simp
        · exact hp (by simp [injective p _ (List.not_mem_of_not_mem_cons hp) old first eq])
        · exact hq (by simp [injective q _ (List.not_mem_of_not_mem_cons hq) old second (letter ▸ eq)])
      refine ⟨fun p => r (ℓ p.1).1 (c p), ?_, fun t ht => ?_, fun p q hp hq colour letter => ?_⟩
      · simpa [map.mk, Function.comp_def, paint, signed] using congrArg (map fun x => (x.1, r x.1 x.2)) trivial
      · obtain rfl | ht := List.mem_cons.1 ht
        exacts [by simp [r], by simp only [same t ht]]
      · refine injective p q (List.not_mem_of_not_mem_cons hp) (List.not_mem_of_not_mem_cons hq) ?_ letter
        have := apart p q hp hq letter
        have := apart q p hq hp letter.symm
        simp only [r] at colour
        clear apart injective trivial h
        grind
  obtain ⟨c, trivial, same, injective⟩ := merge ((Ω.map (·.1)).filter fun s => (s, true) ∈ Ω ∧ (s, false) ∈ Ω)
  have agree : ∀ p ∈ Ω, c (p.1, decide ((p.1, true) ∈ Ω)) = c p := by
    rintro ⟨s, _ | _⟩ mem
    · by_cases both : (s, true) ∈ Ω
      · simpa [both] using same s (by simp [mem, both])
      · simp [both]
    · simp [mem]
  refine ⟨fun s => c (s, decide ((s, true) ∈ Ω)), ?_, fun p q hp hq colour => injective p q ?_ ?_ ?_⟩
  · rw [evalWord_letters, ← trivial]
    exact congrArg _ (List.map_congr_left fun p hp => by rw [← agree p hp]; rfl)
  · obtain ⟨s, _ | _⟩ := p <;> have := hp.2 <;> simp at this <;> simp [this]
  · obtain ⟨s, _ | _⟩ := q <;> have := hq.2 <;> simp at this <;> simp [this]
  · rwa [← agree p hp.1, ← agree q hq.1]

private theorem evalWord_flatMap (y : V → G) (l : List ι) (f : ι → List (V × Bool)) :
    evalWord y (l.flatMap f) = (l.map fun i => evalWord y (f i)).prod := by
  induction l <;> simp [*]

/-- The colouring of any solution of a quadratic equation, that is, one in which no variable occurs twice with the same
sign. Make each letter of the solution a variable of its own. -/
private theorem exists_colouring_of_words {R : List (V × Bool)} (nodup : R.Nodup) (n : V → ℕ) (ℓ : V → ℕ → α × Bool)
    (h : evalWord (fun v => spell (n v) fun m => mk [ℓ v m]) R = 1) :
    ∃ (κ : Type) (c : V → ℕ → κ), evalWord (fun v => spell (n v) fun m => mk [paint (c v m) (ℓ v m)]) R = 1 ∧
      ∀ p q, Unpaired R p → Unpaired R q → ∀ m < n p.1, ∀ m' < n q.1, c p.1 m = c q.1 m' →
        signed p.2 (ℓ p.1 m) = signed q.2 (ℓ q.1 m') → p.1 = q.1 ∧ m = m' := by
  let block (p : V × Bool) := (cond p.2 (List.range (n p.1)) (List.range (n p.1)).reverse).map fun m => ((p.1, m), p.2)
  have mem_block (p x) : x ∈ block p ↔ (x.1.1, x.2) = p ∧ x.1.2 < n p.1 := by
    obtain ⟨v, _ | _⟩ := p <;> simp [block] <;> grind
  have value {G : Type} [Group G] (y : V × ℕ → G) :
      evalWord y (R.flatMap block) = evalWord (fun v => spell (n v) fun m => y (v, m)) R := by
    rw [evalWord_flatMap]
    refine congrArg _ (List.map_congr_left fun p _ => ?_)
    obtain ⟨v, _ | _⟩ := p <;> simp [block, evalWord, spell, Function.comp_def, List.prod_inv_reverse]
  have unpaired {p m} (hp : Unpaired R p) (lt : m < n p.1) : Unpaired (R.flatMap block) ((p.1, m), p.2) :=
    ⟨List.mem_flatMap.2 ⟨p, hp.1, (mem_block ..).2 ⟨rfl, lt⟩⟩, fun mem =>
      let ⟨_, hq, mem⟩ := List.mem_flatMap.1 mem; hp.2 (((mem_block ..).1 mem).1 ▸ hq)⟩
  have distinct : (R.flatMap block).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun p _ => .map (fun _ _ h => by simpa using h) ?_, nodup.imp fun ne => ?_⟩
    · cases p.2 <;> simp [List.nodup_range]
    · intro x hp hq
      exact ne (((mem_block ..).1 hp).1.symm.trans ((mem_block ..).1 hq).1)
  obtain ⟨c, trivial, injective⟩ := exists_colouring_of_letters distinct (fun s => ℓ s.1 s.2) ((value _).trans h)
  refine ⟨_, fun v m => c (v, m), (value _).symm.trans trivial, fun p q hp hq m hm m' hm' colour letter => ?_⟩
  simpa using congrArg Prod.fst (injective _ _ (unpaired hp hm) (unpaired hq hm') colour letter)

/-- `Y` describes a map from the surface of shape `σ`, under which the `j`-th boundary circle is freely homotopic to
`x j`. -/
structure Spans (σ : Shape) (x : ℕ → G) (Y : Letter → G) : Prop where
  relator : σ.relator Y = 1
  conj : ∀ j ∈ σ.holes, IsConj (x j) (Y (.x j))

variable {σ : Shape}

theorem Spans.map {x : ℕ → G} {Y : Letter → G} (h : Spans σ x Y) (φ : G →* H) :
    Spans σ (fun j => φ (x j)) fun l => φ (Y l) :=
  ⟨by rw [← Shape.map_relator, h.relator, map_one], fun j hj => φ.map_isConj (h.conj j hj)⟩

theorem Spans.congr {x x' : ℕ → G} {Y : Letter → G} (h : Spans σ x Y) (conj : ∀ j ∈ σ.holes, IsConj (x j) (x' j)) :
    Spans σ x' Y :=
  ⟨h.relator, fun j hj => (conj j hj).symm.trans (h.conj j hj)⟩

/-- A map to a graph factors through its picture. The `m`-th letter on the `j`-th boundary circle is an end of the arc
`c j m`, and each arc is met at most once in each direction. -/
theorem Spans.exists_colouring [Nonempty α] {Y : Letter → FreeGroup α} {s : ℕ → Bool} {n : ℕ → ℕ} {ℓ : ℕ → ℕ → α × Bool}
    (h : Spans σ (fun j => orient (s j) (spell (n j) fun m => .mk [ℓ j m])) Y) :
    ∃ (κ : Type) (c : ℕ → ℕ → κ) (Z : Letter → FreeGroup (α × κ)),
      Spans σ (fun j => orient (s j) (spell (n j) fun m => .mk [paint (c j m) (ℓ j m)])) Z ∧
      (∀ l ∈ σ.letters, FreeGroup.map Prod.fst (Z l) = Y l) ∧
      ∀ i ∈ σ.holes, ∀ j ∈ σ.holes, ∀ m < n i, ∀ m' < n j, c i m = c j m' →
        signed (s i) (ℓ i m) = signed (s j) (ℓ j m') → i = j ∧ m = m' := by
  -- The variables are the handles, the paths to the boundary circles, and the circles.
  let R : List ((Letter ⊕ ℕ) × Bool) :=
    (σ.holes.flatMap fun j => [(.inl (.x j), true), (.inr j, s j), (.inl (.x j), false)]) ++
      (List.range σ.genus).flatMap fun i =>
        [(.inl (.a i), true), (.inl (.b i), true), (.inl (.a i), false), (.inl (.b i), false)]
  let assemble {G : Type} [Group G] (y : Letter ⊕ ℕ → G) : Letter → G
    | .x j => y (.inl (.x j)) * orient (s j) (y (.inr j)) * (y (.inl (.x j)))⁻¹
    | l => y (.inl l)
  have value {G : Type} [Group G] (y : Letter ⊕ ℕ → G) : evalWord y R = σ.relator (assemble y) := by
    simp [R, assemble, evalWord_flatMap, Shape.relator, commutatorElement_def, orient, mul_assoc]
  have nodup : R.Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨by simp, σ.nodup.imp fun ne => ?_⟩,
      List.nodup_flatMap.2 ⟨by simp, List.nodup_range.imp fun ne => ?_⟩, ?_⟩
    · simp [Function.onFun, ne.symm]
    · simp [Function.onFun, ne.symm]
    · simp only [List.mem_flatMap, List.mem_cons]
      grind
  have spelled (g : FreeGroup α) : ∃ (k : ℕ) (f : ℕ → α × Bool), (spell k fun m => .mk [f m]) = g := by
    obtain ⟨w, rfl⟩ := mk_surjective g
    exact ⟨w.length, fun m => w[m]?.getD Classical.ofNonempty,
      (spell_mk ..).trans (congrArg _ (List.ext_getElem (by simp) (by simp +contextual)))⟩
  choose! u hu using fun j hj => isConj_iff.1 (h.conj j hj)
  choose k f hf using fun l : Letter => spelled (match l with | .x j => u j | l => Y l)
  have original : ∀ l ∈ σ.letters, assemble (fun v => spell (v.elim k n) fun m => .mk [v.elim f ℓ m]) l = Y l := by
    rintro (i | i | j) mem <;> simp only [assemble, Sum.elim_inl, Sum.elim_inr, hf]
    exact hu j mem
  obtain ⟨κ, c, trivial, injective⟩ := exists_colouring_of_words nodup (Sum.elim k n) (Sum.elim f ℓ)
    (by rw [value, Shape.relator_congr original, h.relator])
  refine ⟨κ, fun j => c (.inr j), _, ⟨(value _).symm.trans trivial, fun j _ => isConj_iff.2 ⟨_, rfl⟩⟩,
    fun l hl => ?_, fun i hi j hj m hm m' hm' colour letter => ?_⟩
  · rw [← original l hl]
    cases l <;> simp only [assemble, map_mul, map_inv, map_orient, map_spell, map.mk, List.map_singleton, paint]
  · simpa using injective (.inr i, s i) (.inr j, s j) (by simp [Unpaired, R, hi]) (by simp [Unpaired, R, hj])
      m hm m' hm' colour letter

end Pictures

end MappingClasses
