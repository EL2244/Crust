import ConcreteGap.Protocol.Hull
import ConcreteGap.Extraction.Field

/-!
# The parties agree

Each rule refers only to what was said before, so for any secrets there is a conversation that follows the rules. In a
successful visit, both parties have routed the addressed row to the place that they name, and have read it at the position
that Alice named. So both hold the symbol that `Parameters.array` asks for.
-/

namespace ConcreteGap
open Complexity Finset

theorem continued_of_mem {α β : Type} {s : Finset α} (f : s → β) (other : β) {x : α} (h : x ∈ s) :
    continued f other x = f ⟨x, h⟩ := dite_eq_left h

@[simp] theorem continued_val {α β : Type} {s : Finset α} (f : s → β) (other : β) (x : s) : continued f other x = f x :=
  dite_eq_left x.2

namespace Layout
variable {L : Layout} {c c' : Conversation} {s : Secrets L.a} {j β n : ℕ} {v v' : Talk}

theorem mem_visits : (j, β) ∈ L.visits ↔ j < L.K ∧ β < L.buckets j := by
  have : L.buckets j ≤ L.columns := Nat.div_le_self _ _
  simp only [visits, mem_filter, mem_product, mem_range]; omega

variable (L) in
/-- A finite list of bits, arranged as a conversation. -/
noncomputable def said (m : L.Messages) : Conversation := fun j β => continued (fun v => pad (m v)) 0 (j, β)

theorem said_eq (m : L.Messages) (hj : j < L.K) (hβ : β < L.buckets j) :
    L.said m j β = pad (m ⟨(j, β), mem_visits.2 ⟨hj, hβ⟩⟩) := continued_of_mem _ _ _

theorem said_val (m : L.Messages) (v : L.visits) : L.said m v.1.1 v.1.2 = pad (m v) := continued_val _ _ v

/-- The earlier turns can be read from the run that is reached. -/
theorem descend_div (i n : ℕ) : L.descend j β v (i + n) / 2 ^ n = L.descend j β v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (L.turn j v alice (i + n)).val_lt
    rw [← add_assoc, descend, pow_succ', ← Nat.div_div_eq_div_mul, ← ih]
    congr 1; omega

theorem descend_div_self (n : ℕ) : L.descend j β v n / 2 ^ n = β := by
  simpa [descend] using descend_div (L := L) (j := j) (β := β) (v := v) 0 n

theorem Valid.descend_lt (valid : L.Valid) (hj : j < L.K) (hβ : β < L.buckets j) (hn : n ≤ L.depth j)
    (v : Talk) : L.descend j β v n < L.columns / 2 ^ (L.depth j - n) := by
  obtain ⟨N, hN⟩ := valid.dvd_columns j hj
  rw [buckets, hN, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), ← descend_div_self (L := L) (j := j) (β := β) (v := v) n,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at hβ
  refine hβ.trans_le ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 ?_)
  rw [hN, mul_assoc, ← pow_add, Nat.add_sub_cancel' hn, mul_comm]

/-! ## Only earlier stages matter -/

theorem known_congr (h : ∀ k < j, c k = c' k) (y : List F2) (β : ℕ) : L.known c y β j = L.known c' y β j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [known, known, ih fun k hk => h k (by omega), h j j.lt_succ_self]

theorem spent_congr (h : ∀ k < j, c k = c' k) : L.Spent c j = L.Spent c' j :=
  funext fun _ => propext (exists_congr fun k => and_congr_right fun hk => by rw [h k hk])

theorem successful_congr (h : ∀ k < j, c k = c' k) : L.Successful c j = L.Successful c' j := by
  unfold Successful Regular; simp only [known_congr h, spent_congr h]

theorem Follows.congr (follows : L.Follows c s j β v) (h : ∀ k < j, c k = c' k) : L.Follows c' s j β v := by
  have regular : L.Regular c j = L.Regular c' j := by unfold Regular; simp only [known_congr h]
  have discloses : L.Discloses c j = L.Discloses c' j := by unfold Discloses; simp only [spent_congr h]
  exact ⟨follows.position, known_congr h _ _ ▸ follows.tile, regular ▸ follows.label, discloses ▸ follows.turn⟩

/-! ## Only earlier bits matter -/

variable (L c s j β) in
open Classical in
/-- The visit follows the rules until its `n`-th switch. -/
def FollowsUntil (v : Talk) (n : ℕ) : Prop :=
  L.position v = s.position j β ∧
  L.tile v = (if IsNew (L.known c (L.word j) β j) (L.position v, s.spareTile j β)
    then s.order (L.word j) β (L.position v) else s.spareTile j β) ∧
  (∀ l < (L.label j).length,
    L.reported v l = if L.Regular c j β v then s.label (L.word j) β (L.tile v) l else s.spareLabel j β l) ∧
  ∀ X, ∀ i < n, L.turn j v X i =
    if L.Discloses c j β v i then s.setting X (L.switchAt j β v i) + (L.word j).getD i 0 else s.spareTurn X j β i

variable (L j) in
/-- Two talks agree until the `n`-th switch. -/
def SameUntil (n : ℕ) (v' v : Talk) : Prop := ∀ i < 2 * L.a + (L.label j).length + 2 * n, v' i = v i

namespace SameUntil
variable (h : L.SameUntil j n v' v) {i : ℕ}
include h

theorem position : L.position v' = L.position v := funext fun i => h _ (by omega)
theorem tile : L.tile v' = L.tile v := funext fun i => h _ (by omega)
theorem reported (hi : i < (L.label j).length) : L.reported v' i = L.reported v i := h _ (by omega)
theorem turn (X : Party) (hi : i < n) : L.turn j v' X i = L.turn j v X i := h _ (by have := X.toNat_le; omega)

theorem descend (hi : i ≤ n) : L.descend j β v' i = L.descend j β v i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Layout.descend, Layout.descend, ih (by omega), h.turn _ hi]

theorem switchAt (hi : i ≤ n) : L.switchAt j β v' i = L.switchAt j β v i := by
  rw [Layout.switchAt, Layout.switchAt, h.descend hi, h.tile]

theorem reaches (hi : i ≤ n) : L.Reaches j v' i ↔ L.Reaches j v i :=
  and_congr (forall₂_congr fun l hl => by rw [h.reported hl])
    (forall₂_congr fun k hk => by rw [h.turn _ (by omega), h.turn _ (by omega)])

theorem discloses (hi : i ≤ n) : L.Discloses c j β v' i ↔ L.Discloses c j β v i :=
  and_congr (h.reaches hi) (forall₂_congr fun k hk => by rw [h.switchAt (hk.trans hi)])

theorem regular : L.Regular c j β v' ↔ L.Regular c j β v := by rw [Regular, Regular, h.position, h.tile]

theorem followsUntil (follows : L.FollowsUntil c s j β v n) : L.FollowsUntil c s j β v' n := by
  obtain ⟨position, tile, label, turn⟩ := follows
  refine ⟨h.position.trans position, by rwa [h.tile, h.position], fun l hl => ?_, fun X i hi => ?_⟩
  · rw [h.reported hl, h.regular, h.tile, label l hl]
  · rw [h.turn X hi, h.discloses hi.le, h.switchAt hi.le, turn X i hi]

end SameUntil

open Classical in
/-- A visit can be continued, one switch at a time. -/
theorem exists_followsUntil (n : ℕ) : ∃ v, L.FollowsUntil c s j β v n := by
  induction n with
  | zero =>
    let z := s.position j β
    let x := if IsNew (L.known c (L.word j) β j) (z, s.spareTile j β) then s.order (L.word j) β z else s.spareTile j β
    let b (l) := if IsNew (L.known c (L.word j) β j) (z, x) then s.label (L.word j) β x l else s.spareLabel j β l
    let v : Talk := fun i => if i < L.a then pad z i else if i < 2 * L.a then pad x (i - L.a) else b (i - 2 * L.a)
    have position : L.position v = z := funext fun i => by simp [Layout.position, v]
    have tile : L.tile v = x := funext fun i => by simp [Layout.tile, v, show L.a + i < 2 * L.a by omega]
    refine ⟨v, position, by rw [position, tile], fun l _ => ?_, nofun⟩
    have reported : L.reported v l = b l := by simp [Layout.reported, v, show ¬2 * L.a + l < L.a by omega]
    rw [reported, Regular, position, tile]
    convert rfl
  | succ n ih =>
    obtain ⟨v, follows⟩ := ih
    let start := 2 * L.a + (L.label j).length + 2 * n
    let answer (X) := if L.Discloses c j β v n then s.setting X (L.switchAt j β v n) + (L.word j).getD n 0
      else s.spareTurn X j β n
    let v' : Talk := fun i => if i < start then v i else answer (decide (start < i))
    have same : L.SameUntil j n v' v := fun i hi => ite_eq_left hi
    obtain ⟨position, tile, label, turn⟩ := same.followsUntil follows
    refine ⟨v', position, tile, label, fun X i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact turn X i hi
    · rw [same.discloses le_rfl, same.switchAt le_rfl]
      cases X <;> simp [Layout.turn, v', start, answer]

/-- For any secrets, the parties have a conversation. -/
theorem exists_conversation (s : Secrets L.a) : ∃ m : L.Messages, L.IsConversationOf (L.said m) s := by
  suffices ∀ n, ∃ m : L.Messages, ∀ j < n, j < L.K → ∀ β < L.buckets j, L.Follows (L.said m) s j β (L.said m j β) from
    (this L.K).imp fun m h j hj => h j hj hj
  intro n
  induction n with
  | zero => exact ⟨0, nofun⟩
  | succ n ih =>
    obtain ⟨m, follows⟩ := ih
    choose v hv using fun β => exists_followsUntil (c := L.said m) (s := s) (j := n) (β := β) (L.depth n)
    let m' : L.Messages := fun w i => if w.1.1 = n then v w.1.2 i else m w i
    have earlier (k) (hk : k < n) : L.said m k = L.said m' k := funext fun β => by
      simp only [said, continued, m', hk.ne, ite_false]
    refine ⟨m', fun j hj hK β hβ => Follows.congr ?_ fun k hk => earlier k (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact earlier j hj ▸ follows j hj hK β hβ
    · have same : L.SameUntil j (L.depth j) (L.said m' j β) (v β) := fun i hi => by
        rw [said_eq m' hK hβ]; exact (dite_eq_left hi).trans (ite_eq_left rfl)
      obtain ⟨position, tile, label, turn⟩ := same.followsUntil (hv β)
      exact ⟨position, tile, label, turn⟩

/-! ## What a conversation says is true -/

section True
variable (talk : L.IsConversationOf c s) (affine : ∀ y β, IsAffineMap (s.order y β))

/-- If the known pairs are right, Bob uses his order exactly in the regular visits. -/
theorem Follows.regular_iff (follows : L.Follows c s j β v)
    (right : ∀ w ∈ L.known c (L.word j) β j, s.order (L.word j) β w.1 = w.2) :
    L.Regular c j β v ↔ IsNew (L.known c (L.word j) β j) (L.position v, s.spareTile j β) := by
  rw [Regular, follows.tile]
  split_ifs with new
  · exact iff_of_true (fun w hw => ⟨(new w hw).1, fun same =>
      (new w hw).1 ((s.order _ _).injective ((right w hw).trans same))⟩) new
  · rfl

include talk affine

/-- The known pairs do belong to Bob's order. -/
theorem IsConversationOf.known_right {y : List F2} (hβ : β < L.columns / 2 ^ y.length) (hj : j ≤ L.K) :
    ∀ w ∈ L.known c y β j, s.order y β w.1 = w.2 := by
  induction j with
  | zero => exact nofun
  | succ j ih =>
    rw [known]
    split_ifs with new
    · obtain ⟨rfl, regular⟩ := new
      have follows := talk j hj β hβ
      refine joinHull_induction (fun x y z hx hy hz => ?_) (ih (by omega)) ?_
      · simp only [Prod.fst_add, Prod.snd_add, affine _ _ _, hx, hy, hz]
      · exact (follows.tile.trans (ite_eq_left ((follows.regular_iff (ih (by omega))).1 regular))).symm
    · exact ih (by omega)

variable (hj : j < L.K) (hβ : β < L.buckets j)
include hj hβ

theorem IsConversationOf.regular_iff :
    L.Regular c j β (c j β) ↔ IsNew (L.known c (L.word j) β j) (L.position (c j β), s.spareTile j β) :=
  (talk j hj β hβ).regular_iff (talk.known_right affine hβ hj.le)

/-- **Both parties have read at the position that Alice named.** -/
theorem IsConversationOf.readsAt_eq (valid : L.Valid) (success : L.Successful c j β (c j β)) (X : Party) :
    L.readsAt s X (L.word j) β (L.tile (c j β)) = L.position (c j β) := by
  have follows := talk j hj β hβ
  rw [readsAt]
  split
  · have label : L.HasLabel j (s.label (L.word j) β (L.tile (c j β))) := fun l hl => by
      rw [← success.2.1.1 l hl, follows.label l hl, ite_eq_left success.1]
    rw [sum_eq_single_of_mem j (mem_range.2 hj), ite_eq_left ⟨rfl, label⟩, follows.position]
    refine fun k hk ne => ite_eq_right fun ⟨same, label'⟩ => ?_
    rcases lt_or_gt_of_ne ne with lt | lt
    · obtain ⟨l, hl, hl', differ⟩ := valid.labels_differ j hj k lt same
      exact differ ((label l hl).symm.trans (label' l hl'))
    · obtain ⟨l, hl', hl, differ⟩ := valid.labels_differ k (mem_range.1 hk) j lt same.symm
      exact differ ((label' l hl').symm.trans (label l hl))
  · rw [follows.tile, ite_eq_left ((talk.regular_iff affine hj hβ).1 success.1), Equiv.symm_apply_apply]

end True

/-- **Both parties have the route that was announced**, as far as the visit gets without meeting a spent switch. -/
theorem Follows.route_eq (follows : L.Follows c s j β v) (X : Party) (hn : n ≤ L.depth j) (reaches : L.Reaches j v n)
    (unspent : ∀ i < n, ¬L.Spent c j (L.switchAt j β v i)) :
    s.route X (L.tile v) (L.word j) β n = L.descend j β v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have earlier : L.Reaches j v n := ⟨reaches.1, fun i hi => reaches.2 i (by omega)⟩
    have agree : L.turn j v alice n = L.turn j v X n := by cases X; exacts [rfl, reaches.2 n n.lt_succ_self]
    rw [Secrets.route, ih (by omega) earlier fun i hi => unspent i (by omega), descend, agree, follows.turn X n hn,
      ite_eq_left ⟨earlier, fun i hi => unspent i (by omega)⟩, switchAt]

end Layout
end ConcreteGap
