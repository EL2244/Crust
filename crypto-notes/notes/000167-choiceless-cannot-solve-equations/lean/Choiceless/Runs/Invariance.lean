import Choiceless.Model.Renaming
import Choiceless.Runs.Used
/-! An isomorphism between two inputs, extended to objects, commutes with everything that a program does. -/
namespace Choiceless
open HF Finset
noncomputable section

variable {τ δ : Vocabulary} {A B E : Type} [EquivLike E A B] {n : ℕ}

def Location.map (g : A → B) (l : Location δ A) : Location δ B := ⟨l.symbol, fun i => (l.args i).map g⟩

theorem Location.map_bijective (g : E) : Function.Bijective (Location.map (δ := δ) g) :=
  Function.bijective_iff_has_inverse.2
    ⟨map (EquivLike.inv g), fun l => by simp [map, HF.map_map, map_id], fun l => by simp [map, HF.map_map, map_id]⟩

/-- The bijection `g` of the atoms takes the state `S` to `S'`. -/
def MapsState (g : A → B) (S : State δ A) (S' : State δ B) : Prop := ∀ l, S' (l.map g) = (S l).map g

theorem MapsState.successor {g : E} {S : State δ A} {S' : State δ B} (hS : MapsState g S S') {Δ Δ'}
    (hΔ : ∀ (l : Location δ A) (y : HF A), (l.map g, y.map g) ∈ Δ' ↔ (l, y) ∈ Δ) :
    MapsState g (successor S Δ) (successor S' Δ') := fun l => by
  have clash : Clash Δ' ↔ Clash Δ := by
    simp only [Clash, (Location.map_bijective g).2.exists, (map_bijective g).2.exists, hΔ, (map_bijective g).1.ne_iff]
  rw [successor_eq_iff]
  simpa only [clash, (map_bijective g).2.exists, hΔ, hS l, (map_bijective g).1.eq_iff] using successor_eq_iff.1 rfl

theorem MapsState.critical {g : E} {S : State δ A} {S' : State δ B} (hS : MapsState g S S') :
    Set.MapsTo (HF.map g) (critical S) (critical S') := by
  rintro x ((⟨a, rfl⟩ | rfl | rfl) | ⟨l, nonzero, hx⟩)
  · simpa using atom_mem_critical _
  · simpa using zero_mem_critical
  · simpa using one_mem_critical
  refine .inr ⟨l.map g, ?_, ?_⟩ <;> rw [hS l]
  · simpa using (map_bijective g).1.ne nonzero
  · exact hx.imp (congrArg _) fun ⟨i, h⟩ => ⟨i, congrArg _ h⟩

private theorem map_eq_zero (g : E) (x : HF A) : x.map g = 0 ↔ x = 0 := (map_bijective g).1.eq_iff' (HF.map_zero g)
private theorem map_eq_one (g : E) (x : HF A) : x.map g = 1 ↔ x = 1 := (map_bijective g).1.eq_iff' (HF.map_one g)

namespace Iso

variable {𝔄 𝔅 : FinStructure τ} (g : Iso 𝔄 𝔅)

theorem map_static (F : Static τ n) (x : Fin n → HF 𝔄.Elem) :
    F.apply 𝔅 (fun i => (x i).map g) = (F.apply 𝔄 x).map g := by
  have inj := (map_bijective g).1
  cases F with simp only [Static.apply, map_truth, map_set]
  | atoms => exact congrArg _ (Finset.ext fun y => by simp [g.surjective.exists])
  | union => simp only [elems_map, image_biUnion, biUnion_image]
  | theUnique =>
    have single (w) : ((x 0).map g).elems = {HF.map g w} ↔ (x 0).elems = {w} := by
      rw [elems_map, ← image_singleton, (image_injective inj).eq_iff]
    by_cases h : ∃ w, (x 0).elems = {w}
    · have h' : ∃ w, ((x 0).map g).elems = {w} := ⟨_, (single _).2 h.choose_spec⟩
      rw [dite_eq_left h, dite_eq_left h']
      exact singleton_injective (h'.choose_spec.symm.trans ((single _).2 h.choose_spec))
    · rw [dite_eq_right h, dite_eq_right (by simpa only [(map_bijective g).2.exists, single] using h), HF.map_zero]
  | card => rw [elems_map, card_image_of_injective _ inj, map_num]
  | mem => rw [elems_map, inj.mem_finset_image]
  | rel R =>
    refine congrArg truth (propext ?_)
    rw [g.surjective.comp_left.exists]
    refine exists_congr fun a => and_congr ?_ (g.map_rel R a)
    simp only [funext_iff, Function.comp_apply, ← map_atom g, inj.eq_iff]
  | _ => simp [inj.eq_iff, map_eq_zero, map_eq_one]

variable {S : State δ 𝔄.Elem} {S' : State δ 𝔅.Elem}

theorem map_value (hS : MapsState g S S') (t : Term τ δ n) (α : Fin n → HF 𝔄.Elem) :
    t.value 𝔅 S' (HF.map g ∘ α) = (t.value 𝔄 S α).map g := by
  induction t with
  | var v => rfl
  | static F args ih => simp only [Term.value, ih, g.map_static]
  | dynamic F args ih => simp only [Term.value, ih]; exact hS ⟨F, _⟩
  | comprehension body range guard ihb ihr ihg =>
    simp only [Term.value, ihr, elems_map, map_set, filter_image, image_image, ← Fin.comp_cons, ihg, map_eq_one]
    exact congrArg _ (image_congr fun x _ => by simp only [Function.comp_apply, ← Fin.comp_cons, ihb])

theorem map_updates (hS : MapsState g S S') (R : Rule τ δ n) (α : Fin n → HF 𝔄.Elem) (l : Location δ 𝔄.Elem)
    (y : HF 𝔄.Elem) : (l.map g, y.map g) ∈ R.updates 𝔅 S' (HF.map g ∘ α) ↔ (l, y) ∈ R.updates 𝔄 S α := by
  induction R with
  | skip => rfl
  | assign F args t =>
    simp only [Rule.updates, g.map_value hS, Set.mem_singleton_iff, Prod.mk.injEq]
    exact and_congr ((Location.map_bijective g).1.eq_iff (b := ⟨F, _⟩)) (map_bijective g).1.eq_iff
  | ifThenElse guard yes no ihy ihn =>
    simp only [Rule.updates, g.map_value hS, map_eq_one]
    split
    exacts [ihy α, ihn α]
  | forAll range body ih => simp [Rule.updates, g.map_value hS, ← Fin.comp_cons, ih]

theorem map_term_values (hS : MapsState g S S') (t : Term τ δ n) (α : Fin n → HF 𝔄.Elem) :
    t.values 𝔅 S' (HF.map g ∘ α) = HF.map g '' t.values 𝔄 S α := by
  induction t with
  | var v => simp [Term.values]
  | static F args ih | dynamic F args ih =>
    simp only [Term.values, ih, g.map_value hS, Set.image_insert_eq, Set.image_iUnion]
  | comprehension body range guard ihb ihr ihg =>
    simp only [Term.values, g.map_value hS, Set.image_insert_eq, Set.image_iUnion, Set.image_union, elems_map,
      set_biUnion_finset_image, ← Fin.comp_cons, ihb, ihr, ihg]

theorem map_rule_values (hS : MapsState g S S') (R : Rule τ δ n) (α : Fin n → HF 𝔄.Elem) :
    R.values 𝔅 S' (HF.map g ∘ α) = HF.map g '' R.values 𝔄 S α := by
  induction R with simp only [Rule.values, g.map_term_values hS, Set.image_empty, Set.image_iUnion, Set.image_union]
  | ifThenElse guard yes no ihy ihn => rw [ihy, ihn]
  | forAll range body ih => simp only [g.map_value hS, elems_map, set_biUnion_finset_image, ← Fin.comp_cons, ih]

/-- An isomorphism takes the reachable states on one input to those on the other. -/
theorem mapsState (P : Program τ) (i : ℕ) : MapsState g (P.state 𝔄 i) (P.state 𝔅 i) := by
  induction i with
  | zero => exact fun _ => (HF.map_zero g).symm
  | succ i ih =>
    refine ih.successor fun l y => ?_
    rw [← g.map_updates ih, Subsingleton.elim (HF.map g ∘ Fin.elim0) Fin.elim0]

include g in
theorem isTrue_iff (P : Program τ) (F : P.dynamic.Constants) (i : ℕ) : P.IsTrue 𝔅 F i ↔ P.IsTrue 𝔄 F i := by
  rw [Program.IsTrue, Program.IsTrue, ← map_eq_one g, ← g.mapsState P i]
  rw [Location.map, Subsingleton.elim (fun i : Fin 0 => HF.map g _) Fin.elim0]

end Iso
end
end Choiceless
