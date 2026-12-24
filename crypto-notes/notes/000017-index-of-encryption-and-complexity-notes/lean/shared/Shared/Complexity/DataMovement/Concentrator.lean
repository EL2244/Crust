import Shared.Complexity.DataMovement.Steering
import Shared.Complexity.LinearSize.Expanders
import Shared.Complexity.PolyTime.Calculus.Budget

/-!
# A concentrator with a linear number of switches

Following Pippenger, the places of the list are the edges of an expander of degree `8K`. The marked edges are assigned to their
endpoints, at most `K` to each, and every vertex has `K` places in the new list.
-/

noncomputable section
namespace Complexity
open Finset Peeling
set_option synthInstance.maxSize 1024

namespace Concentrator

/-- With no limit on the number of switches, any `K` marked places can be concentrated into `K` places. -/
theorem exists_small (ι : Type) [Fintype ι] [Nonempty ι] {K : ℕ} (pos : 0 < K) :
    ∃ L : Concentrator ι (Fin K), ∀ m, marks m ≤ K → L.Works m := by
  have each (m : ι → Bool) : ∃ target : ι → Fin K, marks m ≤ K → Set.InjOn target {i | m i} := by
    by_cases few : marks m ≤ K
    · obtain ⟨f⟩ : Nonempty ({i // m i} ↪ Fin K) :=
        Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_subtype, Fintype.card_fin])
      refine ⟨fun i => if h : m i then f ⟨i, h⟩ else ⟨0, pos⟩, fun _ i (hi : m i) j (hj : m j) eq => ?_⟩
      simpa [hi, hj] using eq
    · exact ⟨fun _ => ⟨0, pos⟩, fun h => absurd h few⟩
  choose target injective using each
  exact ⟨⟨target, fun m => Function.invFunOn (target m) {i | m i}⟩, fun m few i hi => (injective m few).leftInvOn_invFunOn hi⟩

section Expander
variable {ι V : Type} [Fintype ι] {K : ℕ} (σ : Bool → ι → Equiv.Perm V) (L : Concentrator ι (Fin K))

/-- Given what the two endpoints of an edge have taken, the side to which it goes and its place there. -/
def destination (taken : Bool → ι → Bool) (i : ι) : Bool × Fin K := (taken true i, L.target (taken (taken true i)) i)

/-- Peel for `t` rounds, and apply the small concentrator `L` at every vertex. -/
def ofExpander (t : ℕ) : Concentrator (ι × V) ((Bool × V) × Fin K) where
  target m x :=
    let d := L.destination (fun side i => (after σ K t m).2 ((side, endpoint σ side x), i)) x.1
    ((d.1, endpoint σ d.1 x), d.2)
  source m j := edge σ j.1.1 j.1.2 (L.source (fun i => (after σ K t m).2 (j.1, i)) j.2)

variable {σ L} in
theorem ofExpander_works [Fintype V] [DecidableEq V] (expands : Expands σ K) (pos : 0 < K)
    (small : ∀ m, marks m ≤ K → L.Works m) {m : ι × V → Bool} {t : ℕ} (few : 64 * marks m ≤ Fintype.card V)
    (enough : marks m < 2 ^ t) : (ofExpander σ L t).Works m := by
  intro x marked
  obtain ⟨side, taken⟩ := exists_taken expands pos few enough marked
  have choice (f : Bool → Bool) (h : f side) : f (f true) := by cases side <;> cases h' : f true <;> simp_all
  simp only [ofExpander, destination]
  rw [small _ (taken_le σ K m t _ _).1 x.1 (choice (fun side => (after σ K t m).2 ((side, endpoint σ side x), x.1)) taken),
    edge_endpoint]

end Expander

section Resize
variable {I J I' J' : Type} [DecidableEq I'] (C : Concentrator I' J') (f : I → I') (g : I' → I) (f' : J' → J) (g' : J → J')

/-- The marks on a longer list, in which the new places are not marked. -/
def extendMarks (m : I → Bool) (x : I') : Bool := if f (g x) = x then m (g x) else false

/-- A concentrator with fewer inputs and more outputs. -/
def resize : Concentrator I J where
  target m i := f' (C.target (extendMarks f g m) (f i))
  source m j := g (C.source (extendMarks f g m) (g' j))

theorem marks_extendMarks_le [Fintype I] [Fintype I'] (m : I → Bool) : marks (extendMarks f g m) ≤ marks m :=
  marks_le_of_leftInverse g f fun x => by simp +contextual [extendMarks]

variable {C f g f' g'} in
theorem Works.resize {m : I → Bool} (works : C.Works (extendMarks f g m)) (inputs : ∀ i, g (f i) = i)
    (outputs : ∀ j, g' (f' j) = j) : (C.resize f g f' g').Works m := fun i marked => by
  simp only [Concentrator.resize, outputs]
  rw [works _ (by simpa [extendMarks, inputs] using marked), inputs]

end Resize
end Concentrator

open Concentrator

section Circuits
variable {α : Type} {e : α → Tree} {D K : ℕ} {V t : α → ℕ} {σ : ∀ a, Bool → Fin D → Equiv.Perm (Fin (V a))}
  (hV : PTime e V) (hσ : PTime e fun a => endpoint (σ a)) (hσ' : PTime e fun a => edge (σ a))
include hV hσ hσ'

/-- In a round, each new bit depends on a constant number of old ones. -/
theorem Peeling.uCircO_round : UCircO e (fun a => round (σ a) K) V := by
  have waiting : UCircO e (fun a s => (round (σ a) K s).1) _ :=
    .pi (by ptime) (fun _ => 0) <|
      (UCircO.fixed fun y : Bool × (Bool → Fin D → Bool) => y.1 && decide (∀ side, K < marks (y.2 side))).inputs
        (fun (p : Σ a, Fin D × Fin (V a)) (s : State (Fin D) (Fin (V p.1))) =>
          (s.1 p.2, fun side i => s.1 (edge (σ p.1) side (endpoint (σ p.1) side p.2) i))) (by ptime)
  have taken : UCircO e (fun a s => (round (σ a) K s).2) _ :=
    .pi (by ptime) (fun _ => 0) <|
      (UCircO.fixed fun y : Bool × (Fin D → Bool) × Bool => y.1 || decide (marks y.2.1 ≤ K) && y.2.2).inputs
        (fun (p : Σ a, (Bool × Fin (V a)) × Fin D) (s : State (Fin D) (Fin (V p.1))) =>
          (s.2 p.2, fun i => s.1 (edge (σ p.1) p.2.1.1 p.2.1.2 i), s.1 (edge (σ p.1) p.2.1.1 p.2.1.2 p.2.2)))
        (by ptime)
  exact (waiting.of_le_mul D (by simp)).prodMk (taken.of_le_mul (2 * D) fun a => by simp; grind)

variable (ht : PTime e t)
include ht

theorem Peeling.uCircO_after : UCircO e (fun a => after (σ a) K (t a)) fun a => t a * (V a + 1) :=
  .iterate ht (by ptime) (fun a => after (σ a) K) V (UProj.id.prodMk (by ptime))
    (((uCircO_round (K := K) hV hσ hσ').pull _ ptree_ext).inputs (fun _ => Prod.snd) UProj.id.snd) fun _ _ _ => rfl

theorem steers_ofExpander_source (L : Concentrator (Fin D) (Fin K)) :
    Steers e (fun a => (ofExpander (σ a) L (t a)).source) (fun a => V a + 1) t := by
  intro Y _ _ hY
  have switches : UCircO e (fun a (z : State (Fin D) (Fin (V a)) × (Fin D × Fin (V a) → Y a)) (j : (Bool × Fin (V a)) × Fin K) =>
      z.2 (edge (σ a) j.1.1 j.1.2 (L.source (fun i => z.1.2 (j.1, i)) j.2))) _ :=
    .pi (by ptime) (fun a => len (Y a)) <| (UCircO.select L.source PTime.var.snd (hY.pull _ ptree_ext)).inputs
      (fun (p : Σ a, (Bool × Fin (V a)) × Fin K) (z : State (Fin D) (Fin (V p.1)) × (Fin D × Fin (V p.1) → Y p.1)) =>
        (fun i => z.1.2 (p.2.1, i), fun i => z.2 (edge (σ p.1) p.2.1.1 p.2.1.2 i))) (by ptime)
  exact (switches.of_le_mul (2 * K) fun a => by simp; grind).comp <|
    (((uCircO_after hV hσ hσ' ht).mono fun a => by grind).inputs _ UProj.id.fst).prodMk UProj.id.snd.bigO

theorem steers_ofExpander_target (L : Concentrator (Fin D) (Fin K)) :
    Steers e (fun a => (ofExpander (σ a) L (t a)).target) (fun a => V a + 1) t := by
  intro Y _ _ hY
  have switches : UCircO e (fun a (z : State (Fin D) (Fin (V a)) × ((Bool × Fin (V a)) × Fin K → Y a)) (x : Fin D × Fin (V a)) =>
      (fun d : Bool × Fin K => z.2 ((d.1, endpoint (σ a) d.1 x), d.2))
        (L.destination (fun side i => z.1.2 ((side, endpoint (σ a) side x), i)) x.1)) _ :=
    .pi (by ptime) (fun a => len (Y a)) <| (UCircO.select L.destination PTime.var.fst (hY.pull _ ptree_ext)).inputs
      (fun (p : Σ a, Fin D × Fin (V a)) (z : State (Fin D) (Fin (V p.1)) × ((Bool × Fin (V p.1)) × Fin K → Y p.1)) =>
        (fun side i => z.1.2 ((side, endpoint (σ p.1) side p.2), i),
          fun d : Bool × Fin K => z.2 ((d.1, endpoint (σ p.1) d.1 p.2), d.2))) (by ptime)
  exact (switches.of_le_mul D fun a => by simp; grind).comp <|
    (((uCircO_after hV hσ hσ' ht).mono fun a => by grind).inputs _ UProj.id.fst).prodMk UProj.id.snd.bigO

end Circuits

/-- The concentrators `C r` halve a list of length `2 ^ (r + 1)` with at most `2 ^ r / c` marks. They have a linear number of
switches, their control has `O(r)` gates for each place, and their circuits are written in time `2 ^ O(r)`. -/
structure IsHalving (C : ∀ r, Concentrator (Fin (2 ^ (r + 1))) (Fin (2 ^ r))) (c : ℕ) : Prop where
  works : ∀ r m, c * marks m ≤ 2 ^ r → (C r).Works m
  steers : ∀ {α : Type} {e : α → Tree} {r : α → ℕ}, PTime e r → (PBound e fun a => 2 ^ r a) →
    Steers e (fun a => (C (r a)).target) (fun a => 2 ^ r a) r ∧ Steers e (fun a => (C (r a)).source) (fun a => 2 ^ r a) r

/-- An expander in the form used for peeling, on any number of vertices. -/
theorem exists_expands {α : Type} {e : α → Tree} : ∃ K > 0, ∀ {V : α → ℕ}, PTime e V →
    ∃ σ : ∀ a, Bool → Fin (8 * K) → Equiv.Perm (Fin (V a)), (PTime e fun a => endpoint (σ a)) ∧
      (PTime e fun a => edge (σ a)) ∧ ∀ a, Expands (σ a) K := by
  obtain ⟨K, pos, expanders⟩ := exists_ptime_expander 32
  refine ⟨K, pos, fun {V} hV => ?_⟩
  obtain ⟨π, hπ, hπ', spansFew⟩ := expanders 8 (Listed.fin hV)
  have tables {f : ∀ a, Fin (8 * K) → Fin (V a) → Fin (V a)} (hf : PTime e f) :
      (PTime e fun a (side : Bool) (x : Fin (8 * K) × Fin (V a)) => if side then f a x.1 x.2 else x.2) ∧
        PTime e fun a (side : Bool) v i => (i, if side then f a i v else v) := ⟨by ptime, by ptime⟩
  refine ⟨fun a side i => if side then π a i else 1, ?_, ?_, fun a S small => ?_⟩
  · exact (tables hπ).1.congr fun a => funext fun side => by cases side <;> rfl
  · exact (tables hπ').2.congr fun a => funext fun side => by cases side <;> rfl
  · have := spansFew a (S false) (S true) small
    rw [Fintype.card_fin, mul_assoc] at this
    refine le_trans (Nat.mul_le_mul_left 4 (card_le_card (t := {x | x.2 ∈ S false ∧ π a x.1 x.2 ∈ S true}) ?_)) (by omega)
    exact fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2 false, (mem_filter.1 hx).2 true⟩

/-- **Concentrators with a linear number of switches exist.** -/
theorem exists_isHalving : ∃ C c, IsHalving C c := by
  obtain ⟨K, pos, expanders⟩ := exists_expands (e := budget id)
  have : NeZero K := ⟨pos.ne'⟩
  have power := ptime_two_pow
  obtain ⟨V, hV, enough, notTooMany⟩ : ∃ V : ℕ → ℕ, PTime (budget id) V ∧ (∀ r, 2 ^ r < 4 * K * V r) ∧
      ∀ r, 4 * K * V r ≤ 2 ^ r + 4 * K :=
    ⟨fun r => 2 ^ r / (4 * K) + 1, by ptime, fun r => Nat.lt_mul_div_succ _ (by omega),
      fun r => Nat.add_le_add_right (Nat.mul_div_le ..) _⟩
  have (r : ℕ) : NeZero (V r) := ⟨fun h => by simpa [h] using enough r⟩
  obtain ⟨σ, hσ, hσ', expands⟩ := expanders hV
  obtain ⟨L, small⟩ := exists_small (Fin (8 * K)) pos
  obtain ⟨f, g, hf, hg, inputs⟩ := Listed.exists_leftInverse_of_le (e := budget id) (I := fun r => Fin (2 ^ (r + 1)))
    (J := fun r => Fin (8 * K) × Fin (V r)) (.fin (power.mulNat (.const 2))) (by ptime)
  obtain ⟨f', g', hf', hg', outputs⟩ := Listed.exists_leftInverse_of_le (e := budget id)
    (I := fun r => (Bool × Fin (V r)) × Fin K) (J := fun r => Fin (2 ^ r)) (by ptime) (.fin power)
  refine ⟨fun r => (ofExpander (σ r) L (r + 1)).resize (f r) (g r) (f' r) (g' r), 256 * K, fun r m few i marked => ?_, ?_⟩
  · have some : 1 ≤ marks m := card_pos.2 ⟨i, by simpa using marked⟩
    have extended := marks_extendMarks_le (f r) (g r) m
    have := enough r
    have := notTooMany r
    refine (ofExpander_works (expands r) pos small ?_ ?_).resize (inputs r ?_) (outputs r ?_) i marked
    · rw [Fintype.card_fin]; nlinarith
    · exact lt_of_le_of_lt (by nlinarith) (Nat.pow_lt_pow_succ one_lt_two)
    · simp only [Fintype.card_prod, Fintype.card_fin, pow_succ]; nlinarith
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; nlinarith
  intro α e r hr bound
  have code : PTree e fun a => budget id (r a) := hr.pair (.powNat (.const 2) hr bound)
  have := hf.pull r code
  have := hg.pull r code
  have := hf'.pull r code
  have := hg'.pull r code
  have cost (y : α → ℕ) (a : α) : (V (r a) + 1) * (r a + 1 + 1 + y a) ≤ 6 * (2 ^ r a * (r a + 1 + y a)) :=
    have : V (r a) + 1 ≤ 3 * 2 ^ r a := by nlinarith [notTooMany (r a), Nat.two_pow_pos (r a)]
    (Nat.mul_le_mul this (show _ ≤ 2 * (r a + 1 + y a) by omega)).trans_eq (by ring)
  refine ⟨fun Y _ _ hY => ?_, fun Y _ _ hY => ?_⟩
  · exact (((steers_ofExpander_target (hV.pull r code) (hσ.pull r code) (hσ'.pull r code) hr.succ L Y hY).of_le_mul 6
      (cost _)).inputs (fun a (x : (Fin (2 ^ (r a + 1)) → Bool) × (Fin (2 ^ r a) → Y a)) =>
        (extendMarks (f (r a)) (g (r a)) x.1, fun j => x.2 (f' (r a) j))) (by unfold extendMarks; ptime)).outputs
      (fun a y i => y (f (r a) i)) (by ptime)
  · exact (((steers_ofExpander_source (hV.pull r code) (hσ.pull r code) (hσ'.pull r code) hr.succ L Y hY).of_le_mul 6
      (cost _)).inputs (fun a (x : (Fin (2 ^ (r a + 1)) → Bool) × (Fin (2 ^ (r a + 1)) → Y a)) =>
        (extendMarks (f (r a)) (g (r a)) x.1, fun i => x.2 (g (r a) i))) (by unfold extendMarks; ptime)).outputs
      (fun a y j => y (g' (r a) j)) (by ptime)

end Complexity
