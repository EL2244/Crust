import Vrf.Math.Cut.Main
import Vrf.Hash.Graph.Proof.Predict
import Vrf.Hash.Graph.Statement
/-! # Each slot that is not exposed has a new node, and the counts that follow -/
noncomputable section
namespace Vrf.Hash.Graph.HashGraph
open Classical Finset Vrf.Math
variable {V Val Q ι : Type} {R : Q → Type} (G : HashGraph V Val ι R)

/-- The verifiers of the slots in J see all that the output of slot i reads. -/
def Exposed (J : ι → Prop) (i : ι) : Prop := ∀ v ∈ G.reads i, v ∈ G.pub ∨ ∃ j, J j ∧ v ∈ G.proof j ∪ G.redo j
variable {G}
theorem helpers_mem {J i j} (h : j ∈ G.helpers J i) : J j := by
  obtain ⟨v, -, e⟩ := List.mem_filterMap.1 h
  split_ifs at e with c
  exact Option.some.inj e ▸ c.choose_spec.1
theorem helpers_length (J i) : (G.helpers J i).length ≤ (G.reads i).card :=
  (List.length_filterMap_le ..).trans (length_toList _).le
theorem Exposed.covered {J i} (h : G.Exposed J i) {v} (hv : v ∈ G.reads i) :
    v ∈ G.pub ∨ ∃ j ∈ G.helpers J i, v ∈ G.proof j ∨ v ∈ G.redo j := (h v hv).imp_right fun c =>
  ⟨c.choose, List.mem_filterMap.2 ⟨v, mem_toList.2 hv, dif_pos c⟩, mem_union.1 c.choose_spec.2⟩
theorem Valid.reads (h : G.Valid) (i) : G.reads i ⊆ G.proof i := fun v hv => ((h i).2.2 v hv).1
theorem roots_pub {v} (h : v ∈ G.roots) : v ∈ G.pub := (mem_filter.1 h).1
theorem Leads.mem {i r u} (h : G.Leads i r u) (hr : r ∈ G.redo i) : u ∈ G.redo i := by
  induction h with
  | refl => exact hr
  | tail _ s _ => exact s.2.1

/-- The new node v i of slot i is an input of u i, which leads to the root r i. J i j says that j may help against i. -/
structure New (G : HashGraph V Val ι R) (J : ι → ι → Prop) where
  (v u r : ι → V) (sent : ∀ i, v i ∈ G.proof i) (hidden : ∀ i, v i ∉ G.pub) (root : ∀ i, r i ∈ G.pub ∩ G.redo i)
  (leads : ∀ i, G.Leads i (r i) (u i)) (input : ∀ i, v i ∈ G.inputs (u i))
  (unseen : ∀ i j, J i j → v i ∉ G.proof j ∧ v i ∉ G.redo j)
theorem Valid.new (h : G.Valid) {J : ι → ι → Prop} (no : ∀ i, ¬ G.Exposed (J i) i) : Nonempty (New G J) := by
  simp only [Exposed, not_forall, not_or, not_exists, not_and, mem_union] at no
  choose v hv np nj using no
  choose r hr u hu hi using fun i => ((h i).2.2 _ (hv i)).2
  exact ⟨⟨v, u, r, fun i => h.reads i (hv i), np, hr, hu, hi, nj⟩⟩

namespace New
variable {J : ι → ι → Prop} (n : New G J) (h : G.Valid) {P k T : ℕ} (z : G.Sized P k T)
def inp (G : HashGraph V Val ι R) (a : V) : Finset V := (G.inputs a).toFinset \ G.pub
def way (i : ι) : Finset V := (G.redo i).filter (G.Leads i (n.r i))
theorem redo_u (i) : n.u i ∈ G.redo i := (n.leads i).mem (mem_inter.1 (n.root i)).2
include h z in
theorem opens (i) : Cut.Opens (inp G) k (n.r i) (n.v i) (n.way i) where
  root := mem_filter.2 ⟨(mem_inter.1 (n.root i)).2, .refl⟩
  feeds u hu := by
    have := (mem_filter.1 hu).2; clear hu
    induction this with
    | refl => exact .refl
    | tail p s ih => exact ih.tail ⟨mem_filter.2 ⟨s.1, p⟩, mem_filter.2 ⟨s.2.1, .tail p s⟩, by simp [inp, s.2.2]⟩
  few := by
    refine (card_le_card fun w hw => ?_).trans (z.2 i).1
    simp only [Cut.outside, mem_sdiff, mem_biUnion, inp, way, mem_filter, List.mem_toFinset] at hw
    obtain ⟨⟨a, ⟨ha, la⟩, hw, np⟩, out⟩ := hw
    have := ((h i).1 a ha).2 w hw
    simp only [mem_union, np, false_or] at this
    exact this.resolve_right fun m => out ⟨m, la.tail ⟨ha, m, np, hw⟩⟩
  among := mem_sdiff.2 ⟨mem_biUnion.2 ⟨n.u i, mem_filter.2 ⟨n.redo_u i, n.leads i⟩, by simp [inp, n.input, n.hidden]⟩,
    fun m => disjoint_left.1 (h i).2.1 (n.sent i) (mem_filter.1 m).1⟩
theorem rooted (i) : n.r i ∈ G.roots :=
  mem_filter.2 ⟨(mem_inter.1 (n.root i)).1, i, (mem_inter.1 (n.root i)).2⟩
theorem ne {i j} (e : J i j) : n.v i ≠ n.v j := fun q => (n.unseen i j e).1 (q ▸ n.sent j)
include n h z in
/-- Slots that may all help against each other. -/
theorem free (A : Finset ι) (hA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → J i j) : A.card ≤ P * 2 ^ (k - 1) := by
  have := Cut.any_order (ι := A) _ (fun i => n.r i) (fun i => n.v i) (fun i => n.rooted i)
    (fun i j e => by_contra fun q => n.ne (hA _ i.2 _ j.2 fun e => q (Subtype.ext e)) e) (fun i => n.way i)
    (fun i => n.opens h z i) fun i j m => by
      by_cases e : j.1 = i.1
      · exact (mem_sdiff.1 (n.opens h z i).among).2 (e ▸ m)
      · exact (n.unseen _ _ (hA _ j.2 _ i.2 e)).2 (mem_filter.1 m).1
  exact (Fintype.card_coe A ▸ this).trans (Nat.mul_le_mul_right _ z.1)
end New

variable {may : ι → ι → Prop} [IsPartialOrder ι may] (n : New G fun i j => ¬ may i j) (h : G.Valid) {P k T : ℕ}
  (z : G.Sized P k T)
theorem New.either {i j} (e : i ≠ j) : ¬ may i j ∨ ¬ may j i := by
  by_contra! c; exact e (antisymm c.1 c.2)
theorem New.injective : Function.Injective n.v := fun i j e => by_contra fun q =>
  (New.either (may := may) q).elim (fun c => n.ne c e) fun c => n.ne c e.symm
variable [Fintype ι]
include n h z
theorem New.law : Law may P k T := by
  refine ⟨fun A hA => n.free h z A fun i hi j hj e => hA hi hj e, ?_, fun ⟨i⟩ => (card_pos.2 ⟨_, n.sent i⟩).trans_le (z.2 i).1⟩
  let : PartialOrder ι := { le := may, lt := fun a b => may a b ∧ ¬ may b a, le_refl := refl_of may,
                             le_trans := fun _ _ _ => trans_of may, le_antisymm := fun _ _ => antisymm_of may }
  refine (Cut.partial_order _ n.r n.v n.rooted n.injective n.way (n.opens h z)
    (fun j m => n.hidden j (roots_pub m)) (fun i j m => by_contra fun c => (n.unseen j i c).2 (mem_filter.1 m).1)
    fun i => (card_filter_le ..).trans (z.2 i).2).2.trans ?_
  gcongr; exact z.1
omit z in
theorem New.generated {made} (hm : G.Generates made) : Fintype.card ι ≤ (made.filter (G.hashed ·)).card := by
  refine card_le_card_of_injOn n.u (fun i _ => mem_coe.2 (mem_filter.2 ⟨?_, ((h i).1 _ (n.redo_u i)).1⟩)) fun i _ j _ e => ?_
  · have := n.leads i; generalize n.u i = u at this
    induction this with
    | refl => exact hm.1 (mem_inter.1 (n.root i)).1
    | tail _ s ih => exact hm.2 _ ih ((h i).1 _ s.1).1 _ s.2.2.2
  · have key {i j} (e : n.u i = n.u j) : may i j := by_contra fun c => by
      have := ((h j).1 _ (n.redo_u j)).2 _ (e ▸ n.input i)
      simp [n.hidden i, n.unseen i j c] at this
    exact antisymm (key e) (key e.symm)

/-- a feeds u without passing through a stored node. -/
def Under (G : HashGraph V Val ι R) (store : Set V) (u a : V) : Prop :=
  Relation.ReflTransGen (fun b c => c ∉ store ∧ G.hashed b ∧ c ∈ G.inputs b) u a
theorem New.prover {S U} (K : G.Prover S U) : Fintype.card ι ≤ S * (U + T) := by
  have first (i) : ∃ u ∈ K.store, (u = n.v i ∨ u ∈ G.redo i) ∧ Under G K.store u (n.v i) := by
    by_cases e : n.v i ∈ K.store; · exact ⟨_, e, .inl rfl, .refl⟩
    suffices ∀ a, G.Leads i (n.r i) a → ∃ u ∈ K.store, u ∈ G.redo i ∧ Under G K.store u a by
      obtain ⟨u, h1, h2, h3⟩ := this _ (n.leads i)
      exact ⟨u, h1, .inr h2, h3.tail ⟨e, ((h i).1 _ (n.redo_u i)).1, n.input i⟩⟩
    intro a la
    induction la with
    | refl => exact ⟨_, K.pub (mem_inter.1 (n.root i)).1, (mem_inter.1 (n.root i)).2, .refl⟩
    | @tail b c _ s ih =>
      by_cases m : c ∈ K.store; · exact ⟨c, m, s.2.1, .refl⟩
      obtain ⟨u, h1, h2, h3⟩ := ih
      exact ⟨u, h1, h2, h3.tail ⟨m, ((h i).1 _ s.1).1, s.2.2.2⟩⟩
  choose u hu hr hU using first
  refine (card_le_mul_card_image_of_maps_to (fun i _ => hu i) (U + T) fun a ha => ?_).trans
    (by rw [mul_comm]; exact Nat.mul_le_mul_right _ K.few)
  by_cases c : ∃ i, u i = a ∧ a ∈ G.redo i
  · obtain ⟨i, -, hi⟩ := c
    refine (card_le_card_of_injOn n.v (t := K.work i ∪ G.redo i) (fun j hj => ?_) n.injective.injOn).trans
      ((card_union_le ..).trans (add_le_add (K.makes i).2.2 (z.2 i).2))
    have := hU j; rw [(mem_filter.1 (mem_coe.1 hj)).2] at this; generalize n.v j = b at this
    induction this with
    | refl => simp [hi]
    | @tail b c _ s ih =>
      have s1 : c ∉ K.store := s.1
      rcases mem_union.1 (mem_coe.1 ih) with m | m
      · have := ((K.makes i).1 b m).2 c s.2.2; simp [s1] at this; simp [this]
      · have := ((h i).1 b m).2 c s.2.2
        have p := @(K.makes i).2.1 c
        simp only [mem_union, s1, false_or, mt (@K.pub c) s1, mem_coe] at this p ⊢; tauto
  · rcases (univ.filter (u · = a)).eq_empty_or_nonempty with e | ⟨j, -⟩; · simp [e]
    have := (card_pos.2 ⟨_, n.redo_u j⟩).trans_le (z.2 j).2
    refine (card_le_card_of_injOn n.v (t := {a}) (fun j hj => ?_) n.injective.injOn).trans (by rw [card_singleton]; omega)
    have e := (mem_filter.1 (mem_coe.1 hj)).2
    exact mem_coe.2 (mem_singleton.2 (((hr j).resolve_right fun m => c ⟨j, e, e ▸ m⟩).symm.trans e))
end Vrf.Hash.Graph.HashGraph
