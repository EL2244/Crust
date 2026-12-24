import Ledger.SepAndOk
import Ledger.TermKeyDiscipline
/-! Names of terms -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {Z : Nat} {X X' : List T}
theorem anns_map : ∀ a : List T, anns Z X a = a.map (ann Z X) | [] => rfl | x :: a => by simp [anns, anns_map a]
theorem ann_key {t a k} (h : keyOf (.h t a) = some k) : ann Z X (.h t a) =
    .k (nmT Z X (.h t a)) t (ann Z X k) ((a.eraseIdx (keyPos t)).map (ann Z X)) := by
  simp only [keyOf, Option.ite_none_right_eq_some] at h
  simp [ann, anns_map, h.1, h.2, List.eraseIdx_map]
theorem ann_plain {t a} (h : keyOf (.h t a) = none) : ann Z X (.h t a) = .h t (a.map (ann Z X)) := by
  simp only [keyOf] at h
  cases e : hasKey t <;> simp only [e] at h <;> simp only [ann, anns_map, e]
  simp only [if_true] at h; simp [h]
theorem key_mem {t a k} (h : keyOf (.h t a) = some k) : k ∈ a := by
  simp only [keyOf, Option.ite_none_right_eq_some] at h; exact List.mem_of_getElem? h.2
theorem ann_name {x c} (h : (ann Z X x).name = some c) : c = nmT Z X x ∧ ¬ x.IsW := by
  cases x with
  | w => cases h
  | atom => cases h; exact ⟨rfl, id⟩
  | h t a => cases e : keyOf (.h t a) <;> simp [ann_key, ann_plain, e, KT.name, Tm.IsW] at h ⊢
             exact h.symm
theorem coKind_le (a) : coKind a ≤ 12 ∧ coKind a ≠ 1 := by unfold coKind; split <;> (try split_ifs) <;> omega
theorem kind_h (t a) : kindT (.h t a) ≤ 12 ∧ kindT (.h t a) ≠ 1 := by
  unfold kindT; split <;> first | omega | exact coKind_le _ | contradiction
theorem nm_kind (x) : ((nmT Z X x).1 : Nat) = kindT x := by
  cases x with
  | w => rfl
  | atom i => simp only [nmT, tbl, kindT]; split <;> rfl
  | h t a => have := kind_h t a; simp only [nmT, Fin.ofNat]; omega
theorem nm_inj (f : Fits Z X) {x y} (a : x ∈ X) (b : y ∈ X) (e : nmT Z X x = nmT Z X y) : x = y := by
  have k : kindT x = kindT y := by rw [← nm_kind (Z := Z) (X := X), e, nm_kind]
  have e2 := congrArg (fun c : Nm Z => (c.2 : Nat)) e
  have a' : x ∈ X.filter (kindT · = kindT y) := by simp [a, k]
  have l := (List.length_filter_le (kindT · = kindT y) X).trans f.1
  have la := List.idxOf_lt_length_of_mem a'
  have lb := List.idxOf_lt_length_of_mem (show y ∈ X.filter (kindT · = kindT y) by simp [b])
  have g : (X.filter (kindT · = kindT x)).idxOf x % (Z + 1) = (X.filter (kindT · = kindT y)).idxOf y % (Z + 1) →
      x = y := fun e => (List.idxOf_inj a').1 (by
    rwa [k, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e)
  have at1 : ∀ i, kindT (.atom i) = 1 ∨ kindT (.atom i) = 13 := fun i => by simp only [kindT]; split <;> simp
  cases x <;> cases y
  all_goals first | exact g e2 | skip
  · rename_i i; have := at1 i; rw [← k] at this; simp [kindT] at this
  · rename_i i _; have := at1 i; rw [k] at this; simp [kindT] at this
  · rename_i i j
    have := f.2 i a; have := f.2 j b
    simp only [nmT, tbl, Fin.ofNat] at e2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
    simp only [kindT] at k; congr 1; split_ifs at k <;> omega
  · rename_i i t m; have := at1 i; have := kind_h t m; omega
  · rename_i t m i; have := at1 i; have := kind_h t m; omega
theorem nm_ext (p : X <+: X') {x} (a : x ∈ X) : nmT Z X' x = nmT Z X x := by
  obtain ⟨l, rfl⟩ := p; have a' : x ∈ X.filter (kindT · = kindT x) := by simp [a]
  cases x <;> simp only [nmT, List.filter_append, List.idxOf_append_of_mem a']
theorem subss_mem {x} : ∀ {a : List T}, x ∈ a → subs x ⊆ subss a
  | _ :: _, .head _ => List.subset_append_left _ _
  | _ :: _, .tail _ m => List.Subset.trans (subss_mem m) (List.subset_append_right _ _)
theorem Sub.subs {y x} (h : Sub y x) : subs y ⊆ subs x := by
  induction h with
  | refl => exact List.Subset.refl _
  | arg m _ ih => exact List.Subset.trans ih (List.Subset.trans (subss_mem m) (List.subset_cons_self _ _))
theorem Sub.trans {z y x} (g : Sub z y) (h : Sub y x) : Sub z x := by
  induction h with | refl => exact g | arg m _ ih => exact .arg m ih
theorem self_mem {x : T} (h : ¬ x.IsW) : x ∈ subs x := by cases x <;> simp_all [subs, Tm.IsW]
mutual
theorem ann_ext (p : X <+: X') : ∀ x, subs x ⊆ X → ann Z X' x = ann Z X x
  | .w _, _ => rfl
  | .atom _, _ => rfl
  | .h t a, h => by
    simp only [ann, anns_ext p a (List.Subset.trans (List.subset_cons_self _ _) h), nm_ext p (h (.head _))]
theorem anns_ext (p : X <+: X') : ∀ a, subss a ⊆ X → anns Z X' a = anns Z X a
  | [], _ => rfl
  | x :: a, h => by
    simp only [anns, ann_ext p x (List.Subset.trans (List.subset_append_left _ _) h),
      anns_ext p a (List.Subset.trans (List.subset_append_right _ _) h)]
end
theorem meet_pre (l) : X <+: meet X l := List.prefix_append _ _
theorem meet_sub (l) : l ⊆ meet X l := fun x m => by by_cases h : x ∈ X <;> simp [meet, h, m]

/-- S holds all keys of kind below j -/
def Below (j : Nat) (S : List (Nm Z)) : Prop := ∀ c : Nm Z, 1 ≤ (c.1 : Nat) → (c.1 : Nat) < j → c ∈ S
theorem mem_keys {c : Nm Z} : c ∈ keyList Z ↔ 1 ≤ (c.1 : Nat) ∧ (c.1 : Nat) < 13 := by
  simp only [keyList, List.mem_reverse, List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, h, i, rfl⟩; simp only [Fin.ofNat]; omega
  · exact fun h => ⟨c.1, by omega, c.2, Prod.ext (Fin.ext (Nat.mod_eq_of_lt c.1.2)) rfl⟩
theorem keys_sorted : (keyList Z).Pairwise fun a b => a ≠ b ∧ (b.1 : Nat) ≤ a.1 := by
  rw [keyList, List.pairwise_reverse, List.pairwise_flatMap]
  refine ⟨fun j _ => List.pairwise_map.2 ((List.nodup_finRange _).imp fun h => ⟨by simpa using h.symm, le_rfl⟩),
    (List.pairwise_lt_range' (s := 1) (n := 12)).imp_of_mem fun {i j} a b h x m y m' => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m'
  rw [List.mem_range'_1] at a b
  simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.ofNat]; omega
theorem turn {K : Nm Z} {S} (h : K :: S <:+ keyList Z) :
    K ∉ S ∧ 1 ≤ (K.1 : Nat) ∧ (K.1 : Nat) ≤ 12 ∧ Below K.1 S := by
  have m := mem_keys.1 (h.subset (.head _))
  obtain ⟨l, e⟩ := h
  have s := keys_sorted (Z := Z); rw [← e, List.pairwise_append, List.pairwise_cons] at s
  refine ⟨fun m => (s.2.1.1 K m).1 rfl, m.1, by omega, fun c a b => ?_⟩
  have := mem_keys.2 ⟨a, by omega⟩; rw [← e] at this
  rcases List.mem_append.1 this with g | g
  · have := (s.2.2 c g K (.head _)).2; omega
  · rcases List.mem_cons.1 g with rfl | g; omega; exact g
def Ord (x : T) : Prop := ∀ t a, Sub (.h t a) x → kindT (.h t a) ≠ 0 → Under (kindT (.h t a)) (.h t a)
theorem Ord.sub {y x} (o : Ord x) (s : Sub y x) : Ord y := fun t a g => o t a (g.trans s)
theorem Ord.name {x} (o : Ord x) (k : kindT x ≠ 0) : (ann Z X x).name = some (nmT Z X x) := by
  cases x with
  | w => exact absurd rfl k
  | atom => rfl
  | h t a => obtain ⟨k, e, -⟩ := o t a (.refl _) k; rw [ann_key e]; rfl
theorem Ord.isKey {x j} {S : List (Nm Z)} (o : Ord x) (b : Below j S) (u : (∃ i, x = .atom i) ∨ Under j x) :
    (ann Z X x).IsKey S (nmT Z X x) := by
  rcases u with ⟨i, rfl⟩ | ⟨k, e, a, c⟩
  · rfl
  · cases x with
    | h t l =>
      rw [ann_key e]; refine ⟨rfl, ?_⟩
      simpa [KT.under, (o.sub (.arg (key_mem e) (.refl _))).name (by omega)] using b _ (by rwa [nm_kind]) (by rwa [nm_kind])
    | _ => cases e
theorem Ord.kind {x j} {S : List (Nm Z)} (o : Ord x) (b : Below j S) (k : kindT x = j) (p : 1 ≤ j) :
    (ann Z X x).IsKey S (nmT Z X x) := o.isKey b (by
  cases x with
  | w => simp [kindT] at k; omega
  | atom i => exact .inl ⟨i, rfl⟩
  | h t a => exact .inr (k ▸ o t a (.refl _) (by omega)))
end PrunedLedger
