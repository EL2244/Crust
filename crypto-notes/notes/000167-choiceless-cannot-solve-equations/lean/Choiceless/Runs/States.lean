import Choiceless.Runs.Expressions
/-! From matching updates to matching states, and from matching states to matching sets of active objects. -/
namespace Choiceless
open HF Finset

variable {τ δ : Vocabulary} {𝔄 𝔄' : FinStructure τ} {D : Set (HF 𝔄.Elem)} {D' : Set (HF 𝔄'.Elem)} {k r : ℕ}
  {h : Pebbles 𝔄 𝔄'} {u v : Update δ 𝔄.Elem} {u' v' : Update δ 𝔄'.Elem}

/-- The nonzero entries of a state. -/
def stored {A : Type} (S : State δ A) : Set (Update δ A) := {u | S u.1 = u.2 ∧ u.2 ≠ 0}

theorem stored_successor {A : Type} (S : State δ A) (Δ : Set (Update δ A)) : stored (successor S Δ) ⊆ Δ ∪ stored S := by
  rintro ⟨l, y⟩ ⟨rfl : successor S Δ l = y, nonzero⟩
  exact (successor_cases S Δ l).imp_right fun old => ⟨old, nonzero⟩

/-- Enough pebbles for the objects in an update. -/
noncomputable def Vocabulary.pebbles (δ : Vocabulary) : ℕ := (⨆ F : Σ j, δ.Functions j, F.1) + 1

namespace PebbledUpdate

theorem mono {h₁} (hu : PebbledUpdate h u u') (ext : h ⊆ h₁) : PebbledUpdate h₁ u u' := by
  obtain ⟨F, hx, hy⟩ := hu
  exact .mk F (fun i => ext (hx i)) (ext hy)

theorem value (hu : PebbledUpdate h u u') : (u.2, u'.2) ∈ h := by cases hu; assumption

theorem location_eq (iso : IsPartialIso 𝔄 𝔄' D D' h) (hu : PebbledUpdate h u u') (hv : PebbledUpdate h v v') :
    u.1 = v.1 ↔ u'.1 = v'.1 := by
  obtain @⟨j, F, _, _, _, _, hx, -⟩ := hu
  obtain @⟨j', F', _, _, _, _, hz, -⟩ := hv
  by_cases e : j = j'
  · subst e
    simp [funext_iff, fun i => iso.eq (hx i) (hz i)]
  · simp [e]

/-- Pick up the pebbles that are not on the update. -/
theorem restrict [Finite δ.Symbols] (hu : PebbledUpdate h u u') :
    ∃ h₀ ⊆ h, h₀.card ≤ δ.pebbles ∧ PebbledUpdate h₀ u u' := by
  have := Finite.sum_left (α := Σ j, δ.Functions j) (Σ j, δ.Relations j)
  obtain @⟨j, F, x, x', y, y', hx, hy⟩ := hu
  refine ⟨insert (y, y') (univ.image fun i => (x i, x' i)), insert_subset hy (image_subset_iff.2 fun i _ => hx i), ?_,
    .mk F (fun i => mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))) (mem_insert_self _ _)⟩
  grw [card_insert_le, card_image_le, card_fin]
  exact Nat.succ_le_succ (Finite.le_ciSup (Sigma.fst (β := δ.Functions)) ⟨j, F⟩)

end PebbledUpdate

namespace WinningStrategy

/-- The strategy respects the two states, and matches their nonzero entries. -/
structure Corresponds (G : WinningStrategy 𝔄 𝔄' D D' k) (r : ℕ) (S : State δ 𝔄.Elem) (S' : State δ 𝔄'.Elem) :
    Prop where
  respects : G.Respects S S'
  stored : G.Matches PebbledUpdate r ∅ (stored S) (stored S')

variable {G : WinningStrategy 𝔄 𝔄' D D' k} {S : State δ 𝔄.Elem} {S' : State δ 𝔄'.Elem} {Δ : Set (Update δ 𝔄.Elem)}
  {Δ' : Set (Update δ 𝔄'.Elem)}

theorem Corresponds.initial : G.Corresponds (δ := δ) r (fun _ => 0) (fun _ => 0) where
  respects pos hu := by simpa only [eq_comm] using eq_zero_iff pos hu.value
  stored _ _ _ _ := ⟨fun _ h => (h.2 h.1.symm).elim, fun _ h => (h.2 h.1.symm).elim⟩

/-- A nullary symbol such as `Halt` is true on both sides or on neither. -/
theorem Respects.isTrue (states : G.Respects S S') (F : δ.Constants) :
    S ⟨F, Fin.elim0⟩ = 1 ↔ S' ⟨F, Fin.elim0⟩ = 1 := by
  obtain ⟨f, -, first⟩ := (spare_empty G.five_le : G.Spare (4 + 1) ∅).bijection
  have pos := (first 1 G.domain.one).1
  have one := (eq_one_iff pos (mem_insert_self _ _)).1 rfl
  exact states pos (.mk F (y := 1) (y' := 1) (fun i => i.elim0) (by simp [one]))

/-- Matching updates clash on both sides or on neither. -/
theorem Matches.clash_iff (H : G.Matches PebbledUpdate r ∅ Δ Δ') (enough : r + r ≤ k) : Clash Δ ↔ Clash Δ' := by
  have clash {A} (Δ : Set (Update δ A)) : Clash Δ ↔ ∃ u ∈ Δ, ∃ v ∈ Δ, u.1 = v.1 ∧ u.2 ≠ v.2 :=
    ⟨fun ⟨_, _, _, hu, hv, ne⟩ => ⟨_, hu, _, hv, rfl, ne⟩, fun ⟨u, hu, v, hv, e, ne⟩ => ⟨u.1, _, _, hu, e ▸ hv, ne⟩⟩
  rw [clash, clash]
  exact H.exists_iff (spare_empty enough) fun _ _ _ ext spare hu =>
    (H.later ext).exists_iff (s := 0) spare.mono fun _ _ _ ext spare hv =>
      and_congr ((hu.mono ext).location_eq spare.iso hv) (spare.iso.eq (ext hu.value) hv.value).not

theorem Respects.successor [Finite δ.Symbols] (states : G.Respects S S') (H : G.Matches PebbledUpdate r ∅ Δ Δ')
    (enough : δ.pebbles + 2 * r ≤ k) : G.Respects (successor S Δ) (successor S' Δ') := by
  intro h u u' pos pebbled
  -- Keep pebbles only on the entry in question. The others are free for finding updates.
  obtain ⟨h₀, sub, size, hu⟩ := pebbled.restrict
  have spare : G.Spare (0 + r) h₀ := ⟨G.restrict pos sub, by omega⟩
  have written : (∃ v ∈ Δ, v.1 = u.1) ↔ ∃ v' ∈ Δ', v'.1 = u'.1 :=
    (H.later (empty_subset _)).exists_iff spare fun _ _ _ ext spare hv => hv.location_eq spare.iso (hu.mono ext)
  have produced : (∃ v ∈ Δ, v.1 = u.1 ∧ v.2 = u.2) ↔ ∃ v' ∈ Δ', v'.1 = u'.1 ∧ v'.2 = u'.2 :=
    (H.later (empty_subset _)).exists_iff spare fun _ _ _ ext spare hv =>
      and_congr (hv.location_eq spare.iso (hu.mono ext)) (spare.iso.eq hv.value (ext hu.value))
  replace written : (∃ z, (u.1, z) ∈ Δ) ↔ ∃ z, (u'.1, z) ∈ Δ' := by simpa using written
  replace produced : (u.1, u.2) ∈ Δ ↔ (u'.1, u'.2) ∈ Δ' := by simpa [← Prod.ext_iff] using produced
  rw [successor_eq_iff, successor_eq_iff, H.clash_iff (by omega), written, produced, states pos pebbled]

theorem Corresponds.successor [Finite δ.Symbols] (states : G.Corresponds r S S') (H : G.Matches PebbledUpdate r ∅ Δ Δ')
    (enough : δ.pebbles + 2 * r ≤ k) : G.Corresponds r (successor S Δ) (successor S' Δ') where
  respects := Respects.successor states.respects H enough
  stored := (H.union states.stored).subset (stored_successor _ _) (stored_successor _ _) fun _ _ _ pos hu =>
    and_congr (Respects.successor states.respects H enough pos hu) (eq_zero_iff pos hu.value).not

theorem Corresponds.critical (states : G.Corresponds r S S') (enough : r < k) :
    G.Matches Pebbled 4 ∅ (critical S) (critical S') := by
  have parts {A} (S : State δ A) :
      Choiceless.critical S = Set.range atom ∪ ({num 0} ∪ {num 1}) ∪ ⋃ u ∈ Choiceless.stored S, u.objects := by
    refine congrArg (Set.range atom ∪ {0, 1} ∪ ·) (Set.ext fun x => ?_)
    simp [Choiceless.stored, Update.objects, and_assoc]
  have objects {A} (u : Update δ A) : u.objects = {u.2} ∪ ⋃ i, {u.1.args i} := by
    ext; simp [Update.objects, eq_comm]
  rw [parts, parts]
  refine (Matches.atoms.mono.union ((Answers.num G.domain.zero).union (Answers.num G.domain.one))).union
    ((states.stored.bind (s := 0) ?_).one_pebble enough).mono
  rintro _ - _ h - - ⟨F, hx, hy⟩
  rw [objects, objects]
  exact (Answers.of_mem hy).union (.iUnion fun i => Answers.of_mem (hx i))

/-- Transitive closures match. We go down one level at a time, and pick up the pebbles after each. -/
theorem Matches.tc {Y Y'} (H : G.Matches Pebbled r ∅ Y Y') (lt : r < k) : G.Matches Pebbled 1 ∅ (tc Y) (tc Y') := by
  let down {A} (Y : Set (HF A)) : Set (HF A) := ⋃ y ∈ Y, y.elems
  have levels {A} (Y : Set (HF A)) : HF.tc Y = ⋃ n, down^[n] Y := by
    refine (tc_subset (fun y hy x hx => ?_) (Set.subset_iUnion (down^[·] Y) 0)).antisymm (Set.iUnion_subset fun n => ?_)
    · obtain ⟨n, hy⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨n + 1, by rw [Function.iterate_succ_apply']; exact Set.mem_iUnion₂.2 ⟨y, hy, hx⟩⟩
    · induction n with
      | zero => exact subset_tc Y
      | succ n ih => rw [Function.iterate_succ_apply']; exact Set.iUnion₂_subset fun y hy => isTransitive_tc Y y (ih hy)
  rw [levels, levels]
  refine .iUnion fun n => ?_
  induction n with
  | zero => exact H.one_pebble lt
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih.bind fun _ _ _ _ _ _ hy => .elems hy).one_pebble (by have := G.five_le; omega)

/-- The active objects of corresponding states match. -/
theorem Corresponds.active (states : G.Corresponds r S S') (enough : r < k) :
    G.Matches Pebbled 1 ∅ (active S) (active S') :=
  (states.critical enough).tc G.five_le

end WinningStrategy
end Choiceless
