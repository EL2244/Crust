import GraphIsomorphism.Configurations.WeisfeilerLeman
import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Complexity.PolyTime.Tactic

/-!
# Computing with configurations (Section 5.4)

On `m` points, time `(m + 1) ^ O(w)` is enough to list the tuples of length up to `w`, to test homogeneity, and to run
the Weisfeiler–Leman refinement of dimension `w`.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Finset

variable {α : Type} {e : α → Tree} {V C : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (C a)] {w : α → ℕ}

theorem ptime_tuplesUpTo (hV : Listed e V) (hw : PTime e w) (time : PBound e fun a => (Fintype.card (V a) + 1) ^ w a) :
    PTime e fun a => tuplesUpTo (V a) (w a) := by
  have padded : Listed e fun a => Fin (w a) → Option (V a) :=
    .pi (.fin hw) (hV.option.pull _ ptree_ext) (time.of_le fun a => by rw [Nat.card_eq_fintype_card]; simp)
  refine .finset_of_list
    (fun a => (allOf (Fin (w a) → Option (V a))).map fun f => (List.finRange (w a)).filterMap fun i => f i)
    (by polytime) fun a u => ?_
  simp only [mem_tuplesUpTo, List.mem_map, mem_allOf, true_and]
  refine ⟨fun len => ⟨fun i => u[i.1]?, ?_⟩, fun ⟨f, h⟩ => h ▸ (List.length_filterMap_le ..).trans (by simp)⟩
  generalize w a = n at len
  induction n generalizing u with
  | zero => simpa using len
  | succ n ih =>
    cases u with
    | nil => simp
    | cons v u => simpa [List.finRange_succ, List.filterMap_map, Function.comp_def] using ih u (by simpa using len)

theorem pdec_homogeneous {χ : ∀ a, List (V a) → C a} {Δ : ∀ a, Finset (V a)} {h : α → ℕ}
    (tuples : PTime e fun a => tuplesUpTo (V a) (w a)) (hχ : PTime (ext e fun a => List (V a)) fun p => χ p.1 p.2)
    (hΔ : PTime e Δ) (hh : PTime e h) (le : ∀ a, h a ≤ w a) : PDec e fun a => Homogeneous (χ a) (h a) (Δ a) := by
  refine PDec.congr (p := fun a => ∀ u ∈ tuplesUpTo (V a) (w a), ∀ v ∈ tuplesUpTo (V a) (w a),
    u.Nodup → v.Nodup → (∀ x ∈ u, x ∈ Δ a) → (∀ x ∈ v, x ∈ Δ a) → u.length ≤ h a →
      v.length = u.length → χ a u = χ a v) (by polytime) fun a => ?_
  have := le a
  simp only [mem_tuplesUpTo]
  exact ⟨fun H u _ v _ => H u v, fun H u v nu nv su sv lu lv => H u (by omega) v (by omega) nu nv su sv lu lv⟩

theorem size_enc_le_of_subset {β : Type} [Coded β] {s t : Finset β} (sub : s ⊆ t) : (enc s).size ≤ (enc t).size := by
  classical
  have : sorted s = (sorted t).filter (· ∈ s) :=
    sorted_eq ((pairwise_lt_sorted t).filter _) fun x => by simpa using @sub x
  exact size_enc_le_of_sublist (l := sorted s) (l' := sorted t) (this ▸ List.filter_sublist)

open WeisfeilerLeman in
/-- The running time of the refinement. Each round is polynomial in the number of tuples, and the state only shrinks. -/
theorem ptime_color [∀ a, DecidableEq (C a)] {R : ∀ a, Bool → List (V a) → C a} (hV : Listed e V) (hw : PTime e w)
    (time : PBound e fun a => (Fintype.card (V a) + 1) ^ w a)
    (hR : PTime (ext e fun a => Bool × List (V a)) fun p => R p.1 p.2.1 p.2.2) (side : Bool) :
    PTime (ext e fun a => List (V a)) fun p => color (w p.1) (R p.1) side p.2 := by
  have tuples := ptime_tuplesUpTo hV hw time
  have pairs : PTime e fun a => tuplesUpTo (V a × V a) (w a) := ptime_tuplesUpTo (hV.prod hV) hw <|
    (time.mul time).of_le fun a => by rw [← mul_pow, Fintype.card_prod]; exact Nat.pow_le_pow_left (by nlinarith) _
  have hnodes : PTime e fun a => nodes (V a) (w a) := by polytime
  have hstart : PTime e fun a => start (w a) (R a) := by polytime
  have round : PTime (ext e fun a => Finset (Node (V a) × Node (V a))) fun p => refine (w p.1) p.2 := by
    have : PTime (ext e fun a => Finset (Node (V a) × Node (V a))) fun p => p.2.filter fun x =>
        x.1.2.length = x.2.2.length ∧ (∀ r ∈ nodes (V p.1) (w p.1), ways p.2 x.1 r = ways p.2 x.2 r) ∧
          ∀ z ∈ tuplesUpTo (V p.1 × V p.1) (w p.1), (∀ y ∈ z, y ∈ x.1.2.zip x.2.2) →
            ((x.1.1, z.map fun y => y.1), (x.2.1, z.map fun y => y.2)) ∈ p.2 := by
      polytime
    refine this.congr fun p => Finset.ext fun x => ?_
    rw [mem_filter]
    refine mem_refine.trans <| and_congr_right fun _ => and_congr_right fun len => and_congr_right fun _ => ?_
    simp only [mem_tuplesUpTo]
    exact forall_select_iff len fun u v => ((x.1.1, u), (x.2.1, v)) ∈ p.2
  have hstable : PTime e fun a => stable (w a) (R a) :=
    .iterate_of_small (f := fun a => refine (w a)) round hstart.card hstart hstart.size
      fun a i _ => size_enc_le_of_subset (sound_iterate i).subset
  polytime

end GraphIsomorphism
