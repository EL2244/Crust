import Superlinear.Balancing.Detours

/-! # The network with the detours

The new network has the old nodes, and its wires are the pieces of the links. Each node checks that the unused places
on its wires hold 0, and that all its copies of an old bit agree. Then it reads off the numbers on its old wires and
applies its old tensor. The assignments that pass all checks correspond exactly to the old ones, so the value is the
same.

The paper reaches this network by splitting, subdividing and fusing wires (operations O5 and O6). Here it is written
down at once. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Classical

/-- The number below `2 ^ n` whose binary digits are given by `P`. -/
def numberWith (n : ℕ) (P : ℕ → Prop) : ℕ := Nat.ofBits fun i : Fin n => P i

theorem testBit_numberWith {n i : ℕ} {P : ℕ → Prop} : (numberWith n P).testBit i ↔ i < n ∧ P i := by
  simp [numberWith, Nat.testBit_ofBits]

namespace Detours
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ} (T : Detours N)
  (A : Translations G Δ) (u : ℕ)

/-- The places at which the node `v` of site 0 sees a 1, if its wire ends carry the numbers `z`. -/
def ones (v : N.Node) (z : T.Wire u × Bool → ℕ) (s : T.Place u) : Prop :=
  ∃ side, T.node (s.1.1.1, side) = v ∧ T.offset (s.1.1.1, side) = s.1.2 ∧ wireBits (Fin u) (z (s.1.1, side)) s.2 = 1

/-- The check of the node `v`. A place with a 1 carries an old bit, and all copies of that bit that `v` sees are 1. -/
def Agrees (δ : Δ) (v : N.Node × G) (on : T.Place u → Prop) : Prop :=
  ∀ s, on s → ∃ x, T.Carries A u δ s x ∧ ∀ s', T.Sees u v s' → T.Carries A u δ s' x → on s'

/-- The number on an old wire, according to the places that hold a 1. -/
def decode (δ : Δ) (on : T.Place u → Prop) (w : N.Wire × G) : ℕ :=
  numberWith (N.load w.1 (A.act w.2 δ)) fun i => ∃ s, on s ∧ T.Carries A u δ s (w, i)

/-- The bits on the new wires that stand for the numbers `z` on the old ones. -/
def encode (δ : Δ) (z : N.Wire × G → ℕ) (w : T.Wire u × G) (i : Fin u) : F2 :=
  if ∃ x, T.Carries A u δ (w, i) x ∧ (z x.1).testBit x.2 then 1 else 0

/-- The static network of the links. -/
abbrev network : Network G Δ where
  Node := N.Node
  Wire := T.Wire u
  node i := T.node (i.1.1, i.2)
  offset i := T.offset (i.1.1, i.2)
  load _ _ := u
  tensor v δ z := 𝟙[T.Agrees A u δ (v, 0) (T.ones u v z)] *
    N.tensor v δ fun i => T.decode A u δ (T.ones u v z) (i.1, N.offset i)
  tensor_local v δ z z' same := by
    have : T.ones u v z = T.ones u v z' :=
      funext fun s => propext (exists_congr fun side => and_congr_right fun here => by rw [same (s.1.1, side) here])
    rw [this]

/-! ## The value is unchanged -/

/-- The places at which the node `v` sees a 1, if the new wires of all sites carry the bits `Z`. -/
abbrev view (Z : T.Wire u × G → Fin u → F2) (v : N.Node × G) (s : T.Place u) : Prop := T.Sees u v s ∧ Z s.1 s.2 = 1

/-- The tensor at any site, in terms of the bits on all wires. -/
theorem tensor_eq (δ : Δ) (Z : T.Wire u × G → Fin u → F2) (v : N.Node) (a : G) :
    (T.network A u).tensor v (A.act a δ) (fun i => wireNumber (Z (i.1, a + T.offset (i.1.1, i.2)))) =
      𝟙[T.Agrees A u δ (v, a) (T.view u Z (v, a))] *
        N.tensor v (A.act a δ) fun i => T.decode A u δ (T.view u Z (v, a)) (i.1, a + N.offset i) := by
  -- Moving places and bits from site 0 to the site `a` respects everything.
  let move {E I : Type} : (E × G) × I ≃ (E × G) × I := ((Equiv.refl E).prodCongr (.addLeft a)).prodCongr (.refl I)
  have sees (s) : T.Sees u (v, 0) s ↔ T.Sees u (v, a) (move s) := exists_congr fun side => by simp [move]
  have on (s) : T.ones u v (fun i => wireNumber (Z (i.1, a + T.offset (i.1.1, i.2)))) s ↔
      T.Sees u (v, a) (move s) ∧ Z (move s).1 (move s).2 = 1 := by
    rw [← sees, Sees, Touches, ← exists_and_right]
    refine exists_congr fun side => ?_
    by_cases h : T.offset (s.1.1.1, side) = s.1.2 <;> simp [move, Prod.map, h]
  refine congrArg₂ _ (ind_congr ?_) (congrArg _ (funext fun i => ?_))
  · exact move.forall_congr fun s => imp_congr (on s) <| move.exists_congr fun x => and_congr (carries_act a) <|
      move.forall_congr fun s' => imp_congr (sees s') (imp_congr (carries_act a) (on s'))
  · exact congrArg₂ numberWith (by rw [act_act, add_comm]) (funext fun j => propext <|
      move.exists_congr fun s => and_congr (on s) (carries_act a))

variable {T A u} {δ : Δ} {z : N.Wire × G → ℕ} {s : T.Place u} {x : (N.Wire × G) × ℕ}

theorem encode_eq_one : T.encode A u δ z s.1 s.2 = 1 ↔ ∃ x, T.Carries A u δ s x ∧ (z x.1).testBit x.2 :=
  ite_eq_left_iff.trans (by simp only [zero_ne_one, imp_false, not_not])

theorem Carries.encoded (carries : T.Carries A u δ s x) : T.encode A u δ z s.1 s.2 = 1 ↔ (z x.1).testBit x.2 :=
  encode_eq_one.trans ⟨fun ⟨_, other, on⟩ => other.unique carries ▸ on, fun on => ⟨x, carries, on⟩⟩

/-- An encoding passes all checks. -/
theorem agrees_encode (v : N.Node × G) : T.Agrees A u δ v (T.view u (T.encode A u δ z) v) := fun _ on =>
  (encode_eq_one.1 on.2).imp fun _ ⟨carries, one⟩ => ⟨carries, fun _ sees copy => ⟨sees, copy.encoded.2 one⟩⟩

/-- Both ends of an old wire read its number off an encoding. -/
theorem Uncongested.decode_encode (h : T.Uncongested A δ) (u0 : 0 < u) (hz : z ∈ N.assignments A δ) (w : N.Wire × G)
    (side : Bool) :
    T.decode A u δ (T.view u (T.encode A u δ z) (N.node (w.1, side), w.2 - N.offset (w.1, side))) w = z w := by
  refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 (testBit_numberWith.trans ⟨?_, fun on => ?_⟩)
  · exact fun ⟨_, s, on, carries⟩ => carries.encoded.1 on.2
  · have active : i < N.load w.1 (A.act w.2 δ) := (Nat.pow_lt_pow_iff_right one_lt_two).1 <|
      (Nat.ge_two_pow_of_testBit on).trans_lt (mem_range.1 (Fintype.mem_piFinset.1 hz w))
    obtain ⟨s, carries, sees⟩ := h.seen_at_end (x := (w, i)) u0 active side
    exact ⟨active, s, ⟨sees, carries.encoded.2 on⟩, carries⟩

/-- What passes all checks is the encoding of its own decoding. -/
theorem Uncongested.encode_decode (h : T.Uncongested A δ) (u0 : 0 < u) {Z : T.Wire u × G → Fin u → F2}
    (agree : ∀ v, T.Agrees A u δ v (T.view u Z v)) : T.encode A u δ (T.decode A u δ fun s => Z s.1 s.2 = 1) = Z := by
  funext w i
  have same : ∀ a b : F2, (a = 1 ↔ b = 1) → a = b := by decide
  refine same _ _ ((encode_eq_one (s := (w, i))).trans ⟨?_, fun on => ?_⟩)
  · -- Some copy of the bit is 1, and the checks pass this on along its path.
    rintro ⟨x, carries, on⟩
    obtain ⟨-, s, on, copy⟩ := testBit_numberWith.1 on
    refine h.connected (on := fun s => Z s.1 s.2 = 1) u0 ?_ copy carries on
    intro v s s' sees sees' carries carries' on
    obtain ⟨y, hy, others⟩ := agree v s ⟨sees, on⟩
    exact (others s' sees' (carries.unique hy ▸ carries')).2
  · -- The node at one end of the new wire has checked that the place is in use.
    obtain ⟨x, carries, -⟩ := agree (_, w.2 - T.offset (w.1.1, false)) (w, i) ⟨⟨false, rfl, sub_add_cancel _ _⟩, on⟩
    exact ⟨x, carries, testBit_numberWith.2 ⟨((T.mem_cargo A).1 carries.mem).1, (w, i), on, carries⟩⟩

/-- **Without congestion, the detours do not change the value.** -/
theorem Uncongested.contraction_eq (h : T.Uncongested A δ) (u0 : 0 < u) :
    N.contraction A δ = (T.network A u).contraction A δ := by
  rw [(T.network A u).contraction_static A (Fin u) fun _ _ => (Fintype.card_fin u).symm,
    sum_congr rfl fun Z _ => prod_congr rfl fun a _ => prod_congr rfl fun v _ => T.tensor_eq A u δ Z v a]
  simp only [prod_mul_distrib, prod_ind]
  refine sum_of_injOn (T.encode A u δ) ?injective (fun _ _ => mem_univ _) ?others_vanish ?same_terms
  case injective =>
    intro z hz z' hz' same
    funext w
    rw [← h.decode_encode u0 hz w false, same, h.decode_encode u0 hz']
  case others_vanish =>
    refine fun Z _ other => mul_eq_zero_of_left (ind_neg fun agree => other ?_) _
    exact ⟨T.decode A u δ fun s => Z s.1 s.2 = 1, Fintype.mem_piFinset.2 fun w => mem_range.2 (Nat.ofBits_lt_two_pow _),
      h.encode_decode u0 fun v => agree v.2 v.1⟩
  case same_terms =>
    intro z hz
    rw [ind_pos fun a v => agrees_encode (v, a), one_mul]
    refine prod_congr rfl fun a _ => prod_congr rfl fun v _ => N.tensor_local _ _ _ _ fun i here => ?_
    simpa only [add_sub_cancel_right, Prod.mk.eta, here] using (h.decode_encode u0 hz (i.1, a + N.offset i) i.2).symm

/-! ## Degree and tameness -/

theorem card_ends (v : N.Node) :
    ((T.network A u).ends v).card = ∑ l, ∑ side, if T.node (l, side) = v then T.capacity l / u + 1 else 0 := by
  rw [Network.ends, card_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine sum_congr rfl fun l _ => sum_comm.trans (sum_congr rfl fun side _ => ?_)
  by_cases here : T.node (l, side) = v <;> simp [here]

/-- A new tensor depends on the data through three things: the old tensor, the bits that the places at the node carry,
and the loads of the old wires at the node. -/
theorem tensor_congr {δ' : Δ} {v : N.Node} (tensor : N.tensor v δ = N.tensor v δ')
    (carries : ∀ {s x}, T.Sees u (v, 0) s → (T.Carries A u δ s x ↔ T.Carries A u δ' s x))
    (loads : ∀ i ∈ N.ends v, N.load i.1 (A.act (N.offset i) δ) = N.load i.1 (A.act (N.offset i) δ')) :
    (T.network A u).tensor v δ = (T.network A u).tensor v δ' := by
  funext z
  have sees {s} (on : T.ones u v z s) : T.Sees u (v, 0) s := on.imp fun _ h => ⟨h.1, (zero_add _).trans h.2.1⟩
  have check : T.Agrees A u δ (v, 0) (T.ones u v z) ↔ T.Agrees A u δ' (v, 0) (T.ones u v z) :=
    forall₂_congr fun s on => exists_congr fun x => and_congr (carries (sees on)) <|
      forall₂_congr fun s' sees => imp_congr (carries sees) Iff.rfl
  refine congrArg₂ (· * ·) (ind_congr check) ?_
  rw [tensor]
  exact N.tensor_local _ _ _ _ fun i here => congrArg₂ numberWith (loads i (Network.mem_ends.2 here))
    (funext fun j => propext (exists_congr fun s => and_congr_right fun on => carries (sees on)))

/-- The new network is tame, if `c` also bounds its degree, the bits that decide the parts of a wire, and the number of
parts that use a link. -/
theorem network_tame {l r c : ℕ} (tame : N.Tame l r c) (degree : (T.network A u).DegreeAtMost c)
    (parts : ∀ e, Reads c (T.part e)) (users : ∀ l, (T.users l).card ≤ c) (thin : u ≤ l) (r0 : 0 < r) :
    (T.network A u).Tame l r (c + (c * (c * (c + c)) + c * c) + 1) where
  degree := degree.mono (by omega)
  load_le _ _ := thin.trans (Nat.le_mul_of_pos_left _ (by omega))
  load_reads _ := .const _
  height v δ z := ((HasHeight.ind (h := 0) _).mul (tame.height _ _ _)).mono (by rw [Nat.zero_add]; gcongr; omega)
  tensor_reads v := by
    have link (i : T.Wire u × Bool) := ((cargo_reads (A := A) tame.load_reads parts (i.1.1, 0)).mono
      (Nat.mul_le_mul_right _ (users _))).comp (A.wiring (T.offset (i.1.1, i.2)))
    have cargo : Reads (c * (c * (c + c))) fun δ (s : {s // T.Sees u (v, 0) s}) => T.Carries A u δ s.1 := by
      refine (Reads.of_family ((T.network A u).ends v) link fun δ δ' same => ?_).mono
        (Nat.mul_le_mul_right _ (degree v))
      funext ⟨s, side, here, site⟩ x
      have := same (s.1.1, side) (Network.mem_ends.2 here)
      rw [zero_add] at site
      simp only [site] at this
      simp only [Carries, this]
    have loads : Reads (c * c) fun δ (i : N.ends v) => N.load i.1.1 (A.act (N.offset i) δ) :=
      (Reads.of_family (N.ends v) (fun i => (tame.load_reads i.1).comp (A.wiring (N.offset i))) fun δ δ' same =>
        funext fun i => same i.1 i.2).mono (Nat.mul_le_mul_right _ (tame.degree v))
    refine (((tame.tensor_reads v).pair (cargo.pair loads)).mono ?_).determines fun δ δ' same => ?_
    · linarith [Nat.le_mul_of_pos_right (c * (c * (c + c)) + c * c) r0]
    · simp only [Prod.mk.injEq] at same
      exact tensor_congr same.1 (fun sees => iff_of_eq (congrFun (congrFun same.2.1 ⟨_, sees⟩) _))
        fun i here => congrFun same.2.2 ⟨i, here⟩

end Detours
end Superlinear
