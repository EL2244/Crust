import Theorems.X690Second.Contents
import Mathlib.Data.Multiset.Basic

/-! X.690: a value of a type has at most one distinguished encoding, and a string represents at most one value. -/
namespace Standards.X690Second.Mathematics

/-! ## Orders -/

/-- 6.3 is the lexicographic order. -/
theorem greater_iff {x y : Bytes} : Greater x y ↔ y < x := by
  constructor
  · rintro (⟨_ | ⟨a, more⟩, h, rfl⟩ | ⟨same, a, _, b, _, rfl, rfl, h⟩)
    · contradiction
    · induction y <;> simp_all
    · induction same <;> simp_all [List.cons_lt_cons_iff, BitVec.lt_def]
  · intro h
    induction h with
    | nil => exact .inl ⟨_, by simp, rfl⟩
    | rel h => exact .inr ⟨[], _, _, _, _, rfl, rfl, h⟩
    | cons _ ih =>
      rcases ih with ⟨m, h, rfl⟩ | ⟨s, a, _, b, _, rfl, rfl, h⟩
      · exact .inl ⟨m, h, rfl⟩
      · exact .inr ⟨_ :: s, a, _, b, _, rfl, rfl, h⟩

/-- 11.6: between complete encodings, the padding makes no difference. -/
theorem ascending_iff {e e' : Encoding} {x y} (h : e.octets = some x) (h' : e'.octets = some y) :
    Ascending x y ↔ x ≤ y := by
  have lt {x y : Bytes} (h : ¬x <+: y) (h' : ¬y <+: x) (a b) : x ++ a < y ++ b ↔ x < y := by
    induction x generalizing y <;> cases y <;> simp_all [List.cons_lt_cons_iff]; grind
  rw [Ascending, greater_iff, ← List.not_lt]
  by_cases e : x = y
  · simp [e, List.lt_irrefl]
  · rw [lt]
    · rintro ⟨z, hz⟩; exact e (octets_prefix h' h (hz.trans (List.append_nil _).symm)).2.symm
    · rintro ⟨z, hz⟩; exact e (octets_prefix h h' (hz.trans (List.append_nil _).symm)).2

theorem mem_mapM {α β : Type} {f : α → Option β} {l m b} (h : List.mapM f l = some m) (hb : b ∈ m) :
    ∃ a ∈ l, f a = some b := by
  induction l generalizing m <;> simp_all [Option.bind_eq_some_iff]; grind

theorem exists_mapM {α β : Type} {f : α → Option β} {m : List β} (h : ∀ b ∈ m, ∃ a, f a = some b) :
    ∃ l : List α, l.mapM f = some m := by
  induction m with
  | nil => exact ⟨[], rfl⟩
  | cons b m ih =>
    obtain ⟨a, ha⟩ := h b (by simp)
    obtain ⟨l, hl⟩ := ih fun b hb => h b (by simp [hb])
    exact ⟨a :: l, by simp [ha, hl]⟩

theorem pairwise_ascending {es : List Encoding} {xs} (h : es.mapM Encoding.octets = some xs) :
    xs.Pairwise Ascending ↔ xs.Pairwise (· ≤ ·) := by
  exact List.Pairwise.iff_of_mem fun ha hb => ascending_iff (mem_mapM h ha).choose_spec.2 (mem_mapM h hb).choose_spec.2

theorem sorted_mk {α : Type} {f : α → Option Bytes} {l : List α} {xs} : Bag.sorted f (Quotient.mk _ l) = some xs ↔
    ∃ ys, l.mapM f = some ys ∧ xs.Perm ys ∧ xs.Pairwise (· ≤ ·) := by
  have all (ys) : l.mapM f = some ys ↔ l.all (f · |>.isSome) ∧ l.filterMap f = ys := by
    induction l generalizing ys with
    | nil => simp [eq_comm]
    | cons a l ih => cases h : f a <;> simp [h, Option.bind_eq_some_iff, ih]
  have sorted (l : List Bytes) : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := (· ≤ ·)) (fun a b c => by simpa using List.le_trans)
      (fun a b => by simpa using List.le_total a b) l
  simp only [Bag.sorted, Quotient.lift_mk, all, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨_, ⟨h, rfl⟩, List.mergeSort_perm .., sorted _⟩
  · rintro ⟨_, ⟨h, rfl⟩, p, s⟩
    exact ⟨h, List.Perm.eq_of_pairwise (fun a b _ _ => List.le_antisymm) (sorted _) s
      ((List.mergeSort_perm ..).trans p.symm)⟩

theorem mapM_perm {α β : Type} {f : α → Option β} {l ys xs} (h : l.mapM f = some ys) (p : xs.Perm ys) :
    ∃ l' : List α, l'.Perm l ∧ l'.mapM f = some xs := by
  obtain ⟨l', h', p'⟩ := List.perm_comp_forall₂ p (forall₂_iff_mapM.2 h).flip
  exact ⟨l', p', forall₂_iff_mapM.1 h'.flip⟩

theorem mapM_bind {α β γ : Type} {f : α → Option β} {g : β → Option γ} {l : List α} :
    l.mapM (fun a => (f a).bind g) = (l.mapM f).bind (·.mapM g) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> cases h' : l.mapM f <;> simp_all

theorem tag_order : (∀ a b c : Tag, a.le b → b.le c → a.le c) ∧ (∀ a b : Tag, a.le b || b.le a) ∧
    ∀ a b : Tag, a.le b → b.le a → a = b := by
  refine ⟨fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ => ?_, fun ⟨a, _⟩ ⟨b, _⟩ => ?_, fun ⟨a, _⟩ ⟨b, _⟩ => ?_⟩
  · cases a <;> cases b <;> cases c <;> simp [Tag.le, Class.code] <;> omega
  all_goals cases a <;> cases b <;> simp [Tag.le, Class.code] <;> omega

/-! ## The conditions that X.680 puts on types -/

/-- The type has one tag, which an implicit tag can replace. -/
def Tagged : {α : Type} → Ty α → Prop
  | _, .choice .. | _, .any => False
  | _, .implicit _ T | _, .via T .. => Tagged T
  | _, _ => True

/-- The tags that can come first in a sequence, or anywhere in a set. -/
def Follows (ordered : Bool) (t : Tag) : {α : Type} → Components α → Prop
  | _, .nil => False
  | _, .required T C => T.tags t ∨ ¬ordered ∧ ∃ a, Follows ordered t (C a)
  | _, .optional T C | _, .default T _ C _ => T.tags t ∨ Follows ordered t C

mutual
/-- 12.1: the tags tell alternatives and components apart. -/
def Valid : {α : Type} → Ty α → Prop
  | _, .sequence C => Distinct true C
  | _, .set C => Distinct false C
  | _, .choice T U => Valid T ∧ Valid U ∧ ∀ t, T.tags t → ¬U.tags t
  | _, .implicit _ T => Valid T ∧ Tagged T
  | _, .sequenceOf T | _, .setOf T | _, .explicit _ T | _, .containing _ T | _, .via T .. => Valid T
  | _, .boolean | _, .integer | _, .bitString | _, .namedBits | _, .octetString | _, .null | _, .objectIdentifier
  | _, .any => True

def Distinct (ordered : Bool) : {α : Type} → Components α → Prop
  | _, .nil => True
  | _, .required T C => Valid T ∧ ∀ a, Distinct ordered (C a) ∧ ∀ t, T.tags t → ¬ordered → ¬Follows ordered t (C a)
  | _, .optional T C | _, .default T _ C _ => Valid T ∧ Distinct ordered C ∧ ∀ t, T.tags t → ¬Follows ordered t C
end

/-! ## The function that writes -/

theorem tags_write : ∀ {α : Type} (T : Ty α) {v e}, T.write v = some e → T.tags e.tag
  | _, .boolean, _, _, h | _, .integer, _, _, h | _, .bitString, _, _, h | _, .namedBits, _, _, h
  | _, .octetString, _, _, h | _, .null, _, _, h | _, .objectIdentifier, _, _, h => by cases h; rfl
  | _, .sequence _, _, _, h | _, .sequenceOf _, _, _, h | _, .set _, _, _, h | _, .setOf _, _, _, h
  | _, .explicit .., _, _, h | _, .implicit .., _, _, h | _, .containing .., _, _, h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Ty.tags]
  | _, .choice T _, .inl _, _, h => by simp [Ty.tags, tags_write T h]
  | _, .choice _ T, .inr _, _, h => by simp [Ty.tags, tags_write T h]
  | _, .any, _, ⟨⟨c, n⟩, _, _⟩, h => by simp [Ty.write, typed, Ty.tags] at *; grind
  | _, .via T .., _, _, h => tags_write T h

theorem follows_write (ordered : Bool) : ∀ {α : Type} (C : Components α) {v es}, C.write v = some es →
    ∀ e ∈ (if ordered then es.head?.toList else es), Follows ordered e.tag C
  | _, .nil, _, _, h => by cases h; simp
  | _, .required T C, ⟨a, _⟩, _, h => by
    simp only [Components.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, es, h, rfl⟩ := h
    have := follows_write ordered (C a) h
    cases ordered <;> simp_all [Follows, tags_write T he]; grind
  | _, .optional _ C, (none, _), _, h => fun e he => .inr (follows_write ordered C h e he)
  | _, .optional T C, (some _, _), _, h => by
    simp only [Components.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, es, h, rfl⟩ := h
    have := follows_write ordered C h
    cases ordered <;> simp_all [Follows, tags_write T he]
  | _, .default T d C _, (a, _), _, h => by
    rw [Components.write] at h; split at h
    · exact fun e he => .inr (follows_write ordered C h e he)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨e, he, es, h, rfl⟩ := h
      have := follows_write ordered C h
      cases ordered <;> simp_all [Follows, tags_write T he]

theorem nodup_write : ∀ {α : Type} (C : Components α), Distinct false C → ∀ {v es}, C.write v = some es →
    es.Pairwise (·.tag ≠ ·.tag)
  | _, .nil, _, _, _, h => by cases h; simp
  | _, .required T C, d, ⟨a, _⟩, _, h => by
    simp only [Components.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, es, h, rfl⟩ := h
    exact .cons (fun x hx t => (d.2 a).2 _ (tags_write T he) (by simp) (t ▸ follows_write false _ h x hx))
      (nodup_write _ (d.2 a).1 h)
  | _, .optional _ C, d, (none, _), _, h => nodup_write C d.2.1 h
  | _, .optional T C, d, (some _, _), _, h => by
    simp only [Components.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, es, h, rfl⟩ := h
    exact .cons (fun x hx t => d.2.2 _ (tags_write T he) (t ▸ follows_write false _ h x hx)) (nodup_write _ d.2.1 h)
  | _, .default T _ C _, d, (a, _), _, h => by
    rw [Components.write] at h; split at h
    · exact nodup_write C d.2.1 h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨e, he, es, h, rfl⟩ := h
      exact .cons (fun x hx t => d.2.2 _ (tags_write T he) (t ▸ follows_write false _ h x hx)) (nodup_write _ d.2.1 h)

/-- 10.3: components with different tags have one order. -/
theorem sort_iff {es sent : List Encoding} (h : es.Pairwise (·.tag ≠ ·.tag)) :
    sent.Perm es ∧ sent.Pairwise (·.tag.le ·.tag) ↔ sent = es.mergeSort (·.tag.le ·.tag) := by
  have s := List.pairwise_mergeSort (le := fun a b : Encoding => a.tag.le b.tag) (fun _ _ _ => tag_order.1 _ _ _)
    (fun _ _ => tag_order.2.1 _ _) es
  have p := List.mergeSort_perm es (·.tag.le ·.tag)
  refine ⟨fun ⟨p', s'⟩ => List.Perm.eq_of_pairwise (fun a b ha hb ab ba => ?_) s' s (p'.trans p.symm),
    fun e => e ▸ ⟨p, s⟩⟩
  by_contra ne
  have : Std.Symm fun a b : Encoding => a.tag ≠ b.tag := ⟨fun _ _ => Ne.symm⟩
  exact h.forall (p'.subset ha) (p.subset hb) ne (tag_order.2.2 _ _ ab ba)

mutual
/-- 7.4: the distinguished rules leave no alternative. -/
theorem encodes_iff : ∀ {α : Type} (T : Ty α), Valid T → ∀ {v e}, T.Encodes .distinguished v e ↔ T.write v = some e
  | _, .boolean, _, _, e | _, .integer, _, _, e | _, .bitString, _, _, e | _, .octetString, _, _, e | _, .null, _, _, e
  | _, .objectIdentifier, _, _, e => by
    simp [Ty.Encodes, Ty.write, boolean_iff, integer_iff, segmented_iff, bit_iff, oid_iff, eq_comm (a := e)]
  | _, .namedBits, _, _, e => by
    simp [Ty.Encodes, Ty.write, trimmed_iff, segmented_iff, bit_iff, eq_comm (a := e), -bit_one, -bit_zero]
  | _, .sequence C, d, _, _ => by
    simp [Ty.Encodes, Ty.write, components_iff true C d, series_iff, Option.bind_eq_some_iff]; grind
  | _, .sequenceOf T, d, _, _ => by
    have : T.Encodes .distinguished = (T.write · = some ·) := by ext; exact encodes_iff T d
    simp [Ty.Encodes, Ty.write, this, pairs_iff, forall₂_iff_mapM, series_iff, Option.bind_eq_some_iff]; grind
  | _, .set C, d, _, _ => by
    simp only [Ty.Encodes, Ty.write, components_iff false C d, series_iff, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, forall_const]
    constructor
    · rintro ⟨c, es, sent, rfl, h, p, s, o⟩; exact ⟨c, ⟨es, h, (sort_iff (nodup_write C d h)).1 ⟨p, o⟩ ▸ s⟩, rfl⟩
    · rintro ⟨c, ⟨es, h, s⟩, rfl⟩
      have := (sort_iff (nodup_write C d h)).2 rfl
      exact ⟨c, es, _, rfl, h, this.1, s, this.2⟩
  | _, .setOf T, d, v, _ => by
    have : T.Encodes .distinguished = (T.write · = some ·) := by ext; exact encodes_iff T d
    induction v using Quotient.ind with | _ l =>
    simp only [Ty.Encodes, Ty.write, this, pairs_octets, forall_const, Option.map_eq_some_iff]
    simp only [pairs_iff, forall₂_iff_mapM]
    constructor
    · rintro ⟨l', es, xs, rfl, e, h, h', o⟩
      exact ⟨xs, e ▸ sorted_mk.2 ⟨xs, by rw [mapM_bind, h]; exact h', .refl _, (pairwise_ascending h').1 o⟩, rfl⟩
    · rintro ⟨xs, h, rfl⟩
      obtain ⟨ys, h, p, o⟩ := sorted_mk.1 h
      obtain ⟨l', p', h⟩ := mapM_perm h p
      obtain ⟨es, h, h'⟩ := Option.bind_eq_some_iff.1 (mapM_bind ▸ h)
      exact ⟨l', es, xs, rfl, Quotient.sound p'.symm, h, h', (pairwise_ascending h').2 o⟩
  | _, .choice T _, d, .inl _, _ => encodes_iff T d.1
  | _, .choice _ T, d, .inr _, _ => encodes_iff T d.2.1
  | _, .explicit _ T, d, _, _ => by
    simp [Ty.Encodes, Ty.write, encodes_iff T d, octets_iff, Option.bind_eq_some_iff]; grind
  | _, .implicit _ T, d, _, _ => by simp [Ty.Encodes, Ty.write, encodes_iff T d.1]; grind
  | _, .any, _, _, _ => by simp [Ty.Encodes, Ty.write, nested_iff]; grind
  | _, .containing _ T, d, _, _ => by
    simp [Ty.Encodes, Ty.write, encodes_iff T d, octets_iff, segmented_iff, Option.bind_eq_some_iff]; grind
  | _, .via T .., d, _, _ => encodes_iff T d

theorem components_iff (ordered : Bool) : ∀ {α : Type} (C : Components α), Distinct ordered C →
    ∀ {v es}, C.Encodes .distinguished v es ↔ C.write v = some es
  | _, .nil, _, _, _ => by simp [Components.Encodes, Components.write, eq_comm]
  | _, .required T C, d, ⟨a, _⟩, _ => by
    simp [Components.Encodes, Components.write, encodes_iff T d.1, components_iff ordered _ (d.2 a).1,
      Option.bind_eq_some_iff]; grind
  | _, .optional _ C, d, (none, _), _ => components_iff ordered C d.2.1
  | _, .optional T C, d, (some _, _), _ => by
    simp [Components.Encodes, Components.write, encodes_iff T d.1, components_iff ordered C d.2.1,
      Option.bind_eq_some_iff]; grind
  | _, .default T _ C _, d, (_, _), _ => by
    simp only [Components.Encodes, Components.write, encodes_iff T d.1, components_iff ordered C d.2.1]
    split <;> simp [Option.bind_eq_some_iff, *]; grind
end

theorem represents_iff {α : Type} {T : Ty α} (d : Valid T) {v x} :
    T.Represents .distinguished v x ↔ T.encode v = some x := by
  simp [Ty.Represents, Ty.encode, encodes_iff T d, octets_iff, Option.bind_eq_some_iff]

/-! ## The function that reads -/

theorem candidate_retag : ∀ {α : Type} (T : Ty α), Tagged T → ∀ e t, T.candidate {e with tag := t} = T.candidate e
  | _, .boolean, _, _, _ | _, .integer, _, _, _ | _, .bitString, _, _, _ | _, .namedBits, _, _, _
  | _, .octetString, _, _, _ | _, .null, _, _, _ | _, .objectIdentifier, _, _, _ | _, .sequence _, _, _, _
  | _, .sequenceOf _, _, _, _ | _, .set _, _, _, _ | _, .setOf _, _, _, _ | _, .explicit .., _, _, _
  | _, .containing .., _, _, _ => by simp [Ty.candidate]
  | _, .implicit _ T, h, e, t => candidate_retag T h e t
  | _, .via T .., h, e, t => by simp [Ty.candidate, candidate_retag T h]

/-- What is sent for the encodings `es`. -/
def Sent (ordered : Bool) (sent es : List Encoding) : Prop := if ordered then sent = es else sent.Perm es

theorem pick_cons {ordered p sent e es} (s : Sent ordered sent (e :: es)) (h : p e.tag)
    (h' : ¬ordered → ∀ x ∈ es, ¬p x.tag) : ∃ rest, pick ordered p sent = some (e, rest) ∧ Sent ordered rest es := by
  cases ordered <;> simp only [Sent, pick, Bool.false_eq_true, ↓reduceIte] at *
  · refine ⟨_, ?_, by simpa using s.erase e⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨e, s.symm.subset (by simp), h⟩ : (sent.find? (p ·.tag)).isSome)
    have := s.subset (List.mem_of_find?_eq_some hx)
    have := List.find?_some hx
    grind
  · simp [s, h]

theorem pick_none {ordered p sent es} (s : Sent ordered sent es)
    (h : ∀ x ∈ (if ordered then es.head?.toList else es), ¬p x.tag) : pick ordered p sent = none := by
  cases ordered <;> simp only [Sent, pick, Bool.false_eq_true, ↓reduceIte] at *
  · simpa using fun x hx => h x (s.subset hx)
  · simpa [s] using h

theorem mapM_inverse {α β : Type} {f : α → Option β} {g : β → Option α} (h : ∀ {a b}, f a = some b → g b = some a)
    {l m} (e : List.mapM f l = some m) : m.mapM g = some l :=
  forall₂_iff_mapM.1 ((forall₂_iff_mapM.2 e).flip.imp fun _ _ => h)

mutual
theorem candidate_write : ∀ {α : Type} (T : Ty α), Valid T → ∀ {v e}, T.write v = some e → T.candidate e = some v
  | _, .boolean, _, v, _, h => by cases h; cases v <;> simp [Ty.candidate]
  | _, .integer, _, _, _, h => by cases h; simp [Ty.candidate, signed_integerContents]
  | _, .bitString, _, _, _, h => by cases h; simp [Ty.candidate, usedBits_eq (bit_iff.2 rfl)]
  | _, .namedBits, _, _, _, h => by cases h; simp [Ty.candidate, usedBits_eq (bit_iff.2 rfl), natOfBitsLsb_trimmed]
  | _, .octetString, _, _, _, h | _, .null, _, _, _, h => by cases h; rfl
  | _, .objectIdentifier, _, ⟨_, _, _, _⟩, _, h => by
    cases h; simp only [Ty.candidate, subidentifiers_flatMap]; simp [Oid.subidentifiers]; omega
  | _, .sequence C, d, _, _, h => by
    simp only [Ty.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, ⟨es, h, s⟩, rfl⟩ := h
    simp [Ty.candidate, split_iff.2 s, components_candidate true C d h rfl]
  | _, .sequenceOf T, d, _, _, h => by
    simp only [Ty.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, ⟨es, h, s⟩, rfl⟩ := h
    simp [Ty.candidate, split_iff.2 s, mapM_inverse (candidate_write T d) h]
  | _, .set C, d, _, _, h => by
    simp only [Ty.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, ⟨es, h, s⟩, rfl⟩ := h
    simp [Ty.candidate, split_iff.2 s, components_candidate false C d h (List.mergeSort_perm ..)]
  | _, .setOf T, d, v, _, h => by
    obtain ⟨l, es, xs, rfl, rfl, h, h', -⟩ := (encodes_iff (.setOf T) d).2 h
    have h : l.mapM T.write = some es :=
      forall₂_iff_mapM.1 ((pairs_iff.1 h).imp fun _ _ => (encodes_iff T d).1)
    simp [Ty.candidate, split_iff.2 (series_iff.1 ⟨xs, h', rfl⟩), mapM_inverse (candidate_write T d) h]
  | _, .choice T _, d, .inl _, _, h => by simp [Ty.candidate, tags_write T h, candidate_write T d.1 h]
  | _, .choice T U, d, .inr _, _, h => by
    have : ¬T.tags _ := fun t => d.2.2 _ t (tags_write U h)
    simp [Ty.candidate, this, candidate_write U d.2.1 h]
  | _, .explicit _ T, d, _, _, h | _, .containing _ T, d, _, _, h => by
    simp only [Ty.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, ⟨e, h, s⟩, rfl⟩ := h
    simp [Ty.candidate, next_iff.2 ⟨c, s, (List.append_nil c).symm⟩, candidate_write T d h]
  | _, .implicit _ T, d, _, _, h => by
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ty.candidate, candidate_retag T d.2, candidate_write T d.1 he]
  | _, .any, _, _, _, h => by simp [Ty.write] at h; simp [Ty.candidate, h.2]
  | _, .via T _ _ inverse, d, _, _, h => by simp [Ty.candidate, candidate_write T d h, inverse]

theorem components_candidate (ordered : Bool) : ∀ {α : Type} (C : Components α), Distinct ordered C →
    ∀ {v es sent}, C.write v = some es → Sent ordered sent es → C.candidate ordered sent = some v
  | _, .nil, _, _, _, _, _, _ => rfl
  | _, .required T C, d, ⟨a, _⟩, _, _, h, s => by
    simp only [Components.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, es, h, rfl⟩ := h
    obtain ⟨rest, p, s⟩ := pick_cons s (tags_write T he) fun o x hx t =>
      (d.2 a).2 _ t o (follows_write ordered _ h x (by simpa [o]))
    simp [Components.candidate, p, candidate_write T d.1 he, components_candidate ordered _ (d.2 a).1 h s]
  | _, .optional T C, d, (none, _), _, _, h, s => by
    simp [Components.candidate, pick_none s fun x hx t => d.2.2 _ t (follows_write ordered C h x hx),
      components_candidate ordered C d.2.1 h s]
  | _, .optional T C, d, (some _, _), _, _, h, s => by
    simp only [Components.write, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, es, h, rfl⟩ := h
    obtain ⟨rest, p, s⟩ := pick_cons s (tags_write T he) fun o x hx t =>
      d.2.2 _ t (follows_write ordered _ h x (by simpa [o]))
    simp [Components.candidate, p, candidate_write T d.1 he, components_candidate ordered C d.2.1 h s]
  | _, .default T _ C _, d, (_, _), _, _, h, s => by
    rw [Components.write] at h; split at h
    · simp [Components.candidate, pick_none s fun x hx t => d.2.2 _ t (follows_write ordered C h x hx),
        components_candidate ordered C d.2.1 h s, *]
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨e, he, es, h, rfl⟩ := h
      obtain ⟨rest, p, s⟩ := pick_cons s (tags_write T he) fun o x hx t =>
        d.2.2 _ t (follows_write ordered _ h x (by simpa [o]))
      simp [Components.candidate, p, candidate_write T d.1 he, components_candidate ordered C d.2.1 h s]
end

variable {α : Type} {T : Ty α}

theorem decode_eq_some (d : Valid T) {v x} : T.decode x = some v ↔ T.encode v = some x := by
  simp only [Ty.decode, Option.filter_eq_some_iff, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  simp [next_iff.2 ⟨x, h, (List.append_nil x).symm⟩, candidate_write T d he]

/-- 1: the rules serve for decoding. -/
theorem decode_iff (d : Valid T) {v x} : T.decode x = some v ↔ T.Represents .distinguished v x :=
  (decode_eq_some d).trans (represents_iff d).symm

/-- 3.1, 12.1: one string for each value, one value for each string, and no string begins with another. -/
theorem one_to_one (d : Valid T) {v w x y} (h : T.Represents .distinguished v x)
    (h' : T.Represents .distinguished w y) :
    (v = w ↔ x = y) ∧ (x <+: y → x = y) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro rfl; exact Option.some.inj (((represents_iff d).1 h).symm.trans ((represents_iff d).1 h'))
  · rintro rfl; exact Option.some.inj (((decode_iff d).2 h).symm.trans ((decode_iff d).2 h'))
  · obtain ⟨_, -, h⟩ := h
    obtain ⟨_, -, h'⟩ := h'
    rintro ⟨z, hz⟩; exact (octets_prefix (octets_iff.1 h) (octets_iff.1 h') (hz.trans (List.append_nil _).symm)).2

/-- 8.12.3: the values of `SET OF` are Mathlib's multisets. -/
theorem bag_eq (α : Type) : Bag α = Multiset α := rfl

end Standards.X690Second.Mathematics
