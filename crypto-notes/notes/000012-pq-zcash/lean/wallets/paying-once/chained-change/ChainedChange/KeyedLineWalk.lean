import ChainedChange.LineInduction
import Mathlib.Data.List.Perm.Subperm
/-! Keyed lines on an abstract list of mined bundles: the moves on one key form one walk. A move is (leaf before, leaf after, data). -/
set_option linter.deprecated false
namespace LedgerRules.Safe
open List
variable {τ ν δ κ ℓ ε : Type}
inductive Steps : List ℓ → List (ℓ × ℓ × ε) → List ℓ → Prop
  | nil {l} : Steps l [] l
  | cons {a b y y' w r out} : Steps (a ++ y' :: b) r out → Steps (a ++ y :: b) ((y, y', w) :: r) out
/-- each move starts where the one before ended -/
def Walk : ℓ → List (ℓ × ℓ × ε) → ℓ → Prop | c, [], e => c = e | c, m :: r, e => c = m.1 ∧ Walk m.2.1 r e
theorem Walk.app {c e f : ℓ} {a b : List (ℓ × ℓ × ε)} (x : Walk c a e) (y : Walk e b f) : Walk c (a ++ b) f := by
  induction a generalizing c with
  | nil => cases x; exact y
  | cons m a ih => exact ⟨x.1, ih x.2⟩
/-- a number that the moves in p raise by one and the others keep counts the moves in p -/
theorem Walk.count {μ : ℓ → Nat} {p : ℓ × ℓ × ε → Bool} {c e : ℓ} {a} (x : Walk c a e) (h : ∀ m ∈ a, μ m.2.1 = μ m.1 + (p m).toNat) :
    (a.filter p).map (μ ·.1) = range' (μ c) (a.filter p).length := by
  induction a generalizing c with
  | nil => rfl
  | cons m a ih =>
    have u := ih x.2 fun n k => h n (.tail _ k); have := h m (.head _); cases x.1
    cases q : p m <;> simp_all [range'_succ]
theorem Steps.key {p : ℓ → Bool} {l out} {ms : List (ℓ × ℓ × ε)} (s : Steps l ms out) (k : ∀ m ∈ ms, p m.2.1 = p m.1) :
    (l.filter p = [] → ms.filter (p ·.1) = [] ∧ out.filter p = []) ∧ ∀ c, l.filter p = [c] → ∃ e, Walk c (ms.filter (p ·.1)) e ∧ out.filter p = [e] := by
  induction s with
  | nil => exact ⟨fun h => ⟨rfl, h⟩, fun c h => ⟨c, rfl, h⟩⟩
  | @cons a b y y' _ r out _ ih =>
    have ih := ih fun m h => k m (.tail _ h); have e : p y' = p y := k _ (.head _)
    cases q : p y <;> simp only [filter_append, filter_cons, e, q, ite_true, Bool.false_eq_true, ite_false] at ih ⊢
    · exact ih
    · refine ⟨fun h => by simp at h, fun c h => ?_⟩
      cases ha : a.filter p with
      | nil => rw [ha] at h ih; cases (cons.inj h).1; rw [(cons.inj h).2] at ih; exact (ih.2 _ rfl).imp fun _ g => ⟨⟨rfl, g.1⟩, g.2⟩
      | cons => simp [ha] at h
theorem Steps.len {p : ℓ → Bool} {l out} {ms : List (ℓ × ℓ × ε)} (s : Steps l ms out) (k : ∀ m ∈ ms, p m.2.1 = p m.1) : out.countP p = l.countP p := by
  induction s with
  | nil => rfl
  | cons _ ih => have := k _ (.head _); simp_all [countP_cons]
theorem flat_one {α β γ} {f : α → List β} {g : α → γ} {l : List α} (n : (l.map g).Nodup) {a} (m : a ∈ l) (h : ∀ b ∈ l, f b ≠ [] → g b = g a) : l.flatMap f = f a := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    obtain ⟨n1, n2⟩ := nodup_cons.1 n
    rcases mem_cons.1 m with rfl | m
    · rw [flatMap_cons, flatMap_eq_nil_iff.2 fun b k => Classical.byContradiction fun e => n1 (h b (.tail _ k) e ▸ mem_map_of_mem k), append_nil]
    · rw [flatMap_cons, ih n2 m fun b k => h b (.tail _ k), show f b = [] from Classical.byContradiction fun e => n1 (h b (.head _) e ▸ mem_map_of_mem m), nil_append]
theorem sub_one {α β} {f : α → List β} {l : List α} {e} (h : l.flatMap f <+~ [e]) {a} (m : a ∈ l) (n : f a ≠ []) : f a = [e] ∧ ∀ b ∈ l, f b ≠ [] → b = a := by
  obtain ⟨u, v, rfl⟩ := append_of_mem m
  have k := h.length_le; have := length_pos_iff.2 n
  simp only [flatMap_append, flatMap_cons, length_append, length_singleton] at k h
  have e1 : u.flatMap f = [] := length_eq_zero_iff.1 (by omega)
  have e2 : v.flatMap f = [] := length_eq_zero_iff.1 (by omega)
  rw [e1, e2, nil_append, append_nil] at h
  refine ⟨perm_singleton.1 (h.perm_of_length_le this), fun b mb nb => ?_⟩
  rcases mem_append.1 mb with q | q
  · exact (nb (flatMap_eq_nil_iff.1 e1 b q)).elim
  · exact (mem_cons.1 q).resolve_right fun q => nb (flatMap_eq_nil_iff.1 e2 b q)
structure KS (τ ν δ κ ℓ ε : Type) where
  t : τ → Nat
  (leads outs : τ → List (ν × δ))
  orgs : τ → List κ
  ms : τ → List (ℓ × ℓ × ε)
  occ : δ → List ℓ
  key : ℓ → κ
  fst : κ → ℓ
  sp : ν → τ → Prop
  full : τ → Prop       -- no root is dropped
variable [DecidableEq κ] (S : KS τ ν δ κ ℓ ε) (x : κ)
namespace KS
def pool (z : τ) : List ℓ := (S.leads z).flatMap (S.occ ·.2) ++ (S.orgs z).map S.fst
abbrev fx (l : List ℓ) : List ℓ := l.filter (S.key · == x)
abbrev ox (h : ν × δ) : List ℓ := S.fx x (S.occ h.2)
def holds (z : τ) : Bool := !(S.fx x (S.pool z)).isEmpty
def mx (z : τ) : List (ℓ × ℓ × ε) := (S.ms z).filter (S.key ·.1 == x)
structure Laws (X : List τ) : Prop where
  sorted : X.Pairwise fun y z => S.t y ≤ S.t z
  once : X.Pairwise fun y z => ∀ n, S.sp n y → S.sp n z → False
  one : X.Pairwise fun y z => x ∈ S.orgs y → x ∈ S.orgs z → False
  nd : ∀ z ∈ X, ((S.leads z).map (·.1)).Nodup ∧ (S.orgs z).Nodup ∧ (∀ k ∈ S.orgs z, S.key (S.fst k) = k) ∧ ∀ m ∈ S.ms z, S.key m.2.1 = S.key m.1
  head : ∀ z ∈ X, ∀ h ∈ S.leads z, S.sp h.1 z ∧ ∃ y ∈ X, S.t y < S.t z ∧ h ∈ S.outs y
  loc : ∀ z ∈ X, ∃ mid, Steps (S.pool z) (S.ms z) mid ∧ (S.outs z).flatMap (S.occ ·.2) <+~ mid ∧ (S.full z → mid <+~ (S.outs z).flatMap (S.occ ·.2))
/-- what gives z a leaf on x: the origin, or a lead -/
def Src (z : τ) : Option (ν × δ) → Prop | none => x ∈ S.orgs z | some h => h ∈ S.leads z ∧ S.ox x h ≠ []
variable {S x} {X : List τ} (L : S.Laws x X) {z : τ}
include L
theorem Laws.step (m : z ∈ X) : (S.holds x z = false → S.mx x z = [] ∧ (S.outs z).flatMap (S.ox x) = []) ∧
    ∀ c, S.fx x (S.pool z) = [c] → ∃ e, Walk c (S.mx x z) e ∧ (S.outs z).flatMap (S.ox x) <+~ [e] := by
  obtain ⟨mid, s, p, _⟩ := L.loc z m
  obtain ⟨a, b⟩ := s.key (p := (S.key · == x)) fun y k => by rw [(L.nd z m).2.2.2 y k]
  have p := p.filter (S.key · == x); rw [filter_flatMap] at p
  exact ⟨fun h => (a (by simpa [holds] using h)).imp_right fun e => subperm_nil.1 (by rw [e] at p; exact p), fun c h => let ⟨e, u, v⟩ := b c h; ⟨e, u, v ▸ p⟩⟩
theorem Laws.held (m : z ∈ X) {h} (a : h ∈ S.outs z) (b : S.ox x h ≠ []) : z ∈ X.filter (S.holds x) :=
  mem_filter.2 ⟨m, (Bool.eq_false_or_eq_true _).resolve_right fun q => b (flatMap_eq_nil_iff.1 ((L.step m).1 q).2 h a)⟩
theorem Laws.orgs (m : z ∈ X) : S.fx x ((S.orgs z).map S.fst) = if x ∈ S.orgs z then [S.fst x] else [] := by
  obtain ⟨_, n, k, _⟩ := L.nd z m
  rw [fx, filter_map, filter_congr (q := (· == x)) fun y h => by simp [k y h], filter_beq]
  split
  · next h => rw [count_eq_one_of_mem n h]; rfl
  · next h => rw [count_eq_zero.2 h]; rfl
theorem Laws.src (m : z ∈ X.filter (S.holds x)) : ∃ s, S.Src x z s := by
  obtain ⟨m, h⟩ := mem_filter.1 m
  by_cases e : x ∈ S.orgs z; exact ⟨none, e⟩
  simp only [holds, pool, fx, filter_append, L.orgs m, e, ite_false, append_nil, filter_flatMap, Bool.not_eq_true', isEmpty_eq_false_iff] at h
  exact Classical.byContradiction fun n => h (flatMap_eq_nil_iff.2 fun a k => Classical.byContradiction fun q => n ⟨some a, k, q⟩)
/-- The path: every source of x in holder i is the origin (i = 0) or a change of holder i - 1, from a lower block;
    the moves so far are a walk, and the changes of holder i have at most its end on x -/
theorem Laws.path (i : Nat) : ∀ z, (X.filter (S.holds x))[i]? = some z → (∀ s, S.Src x z s → i = 0 ∧ s = none ∨
      ∃ j y h, i = j + 1 ∧ (X.filter (S.holds x))[j]? = some y ∧ S.t y < S.t z ∧ s = some h ∧ h ∈ S.outs y) ∧
    ∃ e, Walk (S.fst x) (((X.filter (S.holds x)).take (i + 1)).flatMap (S.mx x)) e ∧ (S.outs z).flatMap (S.ox x) <+~ [e] := by
  induction i using Nat.strongRecOn with | _ i ih =>
  intro z ez
  have mz := mem_of_getElem? ez; have m := (mem_filter.1 mz).1; have li := (List.getElem?_eq_some_iff.1 ez).1
  have pa : ∀ s, S.Src x z s → i = 0 ∧ s = none ∨ ∃ j y h, i = j + 1 ∧ (X.filter (S.holds x))[j]? = some y ∧ S.t y < S.t z ∧ s = some h ∧ h ∈ S.outs y := by
    rintro (_ | h) hs
    · refine .inl ⟨Nat.eq_zero_of_not_pos fun l => ?_, rfl⟩
      have e0 := getElem?_eq_getElem (show 0 < (X.filter (S.holds x)).length by omega)
      obtain ⟨s0, h0⟩ := L.src (mem_of_getElem? e0)
      rcases (ih 0 l _ e0).1 s0 h0 with ⟨_, rfl⟩ | ⟨_, _, _, n, _⟩
      · exact pw_get (L.one.filter _) e0 ez l h0 hs
      · omega
    · obtain ⟨w, y, my, lt, o⟩ := L.head z m h hs.1
      obtain ⟨j, ej⟩ := getElem?_of_mem (L.held my o hs.2)
      have l : j < i := by
        rcases Nat.lt_trichotomy j i with h | rfl | h
        · exact h
        · cases ej.symm.trans ez; omega
        · have := pw_get (L.sorted.filter _) ez ej h; omega
      refine .inr ⟨j, y, h, Nat.le_antisymm (Nat.le_of_not_lt fun g => ?_) l, ej, lt, rfl, o⟩
      have e1 := getElem?_eq_getElem (show j + 1 < (X.filter (S.holds x)).length by omega)
      obtain ⟨s1, h1⟩ := L.src (mem_of_getElem? e1)
      obtain ⟨_, _, u⟩ := (ih j l y ej).2
      rcases (ih _ g _ e1).1 s1 h1 with ⟨n, _⟩ | ⟨_, _, h', n, ej', _, rfl, o'⟩ <;> cases n
      cases ej.symm.trans ej'; cases (sub_one u o hs.2).2 h' o' h1.2
      exact pw_get (L.once.filter _) e1 ez g _ (L.head _ (mem_filter.1 (mem_of_getElem? e1)).1 _ h1.1).1 w
  refine ⟨pa, ?_⟩
  suffices ∃ c, Walk (S.fst x) (((X.filter (S.holds x)).take i).flatMap (S.mx x)) c ∧ S.fx x (S.pool z) = [c] by
    obtain ⟨c, w, f⟩ := this; obtain ⟨e, w', g⟩ := (L.step m).2 c f
    exact ⟨e, by rw [take_add_one, ez, flatMap_append]; exact w.app (by simpa using w'), g⟩
  obtain ⟨s, hs⟩ := L.src mz
  simp only [pool, fx, filter_append, L.orgs m, filter_flatMap]
  rcases pa s hs with ⟨rfl, rfl⟩ | ⟨j, y, h, rfl, ey, _, rfl, o⟩
  · refine ⟨_, rfl, ?_⟩
    rw [if_pos (show x ∈ _ from hs), flatMap_eq_nil_iff.2 fun a k => Classical.byContradiction fun q => ?_, nil_append]
    rcases pa (some a) ⟨k, q⟩ with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  · obtain ⟨e, w, g⟩ := (ih j (by omega) y ey).2
    obtain ⟨g1, g2⟩ := sub_one g o hs.2
    refine ⟨e, w, ?_⟩
    rw [if_neg fun q => ?_, append_nil, flat_one (L.nd z m).1 hs.1 fun a k q => ?_]; exact g1
    · rcases pa (some a) ⟨k, q⟩ with ⟨h, _⟩ | ⟨_, _, _, h, b, _, d, o'⟩ <;> cases h
      cases ey.symm.trans b; cases d; rw [g2 _ o' q]
    · rcases pa none q with ⟨h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h
/-- The moves on x of all mined bundles, in chain order, are one walk from the first leaf; an unspent change with a leaf on x
    has just that one, the end of the walk; it is a change of the last holder and the only such. -/
theorem Laws.walk : ∃ e, Walk (S.fst x) (X.flatMap (S.mx x)) e ∧ ∀ y ∈ X, ∀ h ∈ S.outs y, S.ox x h ≠ [] → (∀ z ∈ X, ¬ S.sp h.1 z) →
    S.ox x h = [e] ∧ (X.filter (S.holds x)).getLast? = some y ∧ ∀ g ∈ S.outs y, S.ox x g ≠ [] → g = h := by
  have e : ∀ Y : List τ, (∀ z ∈ Y, z ∈ X) → Y.flatMap (S.mx x) = (Y.filter (S.holds x)).flatMap (S.mx x) := fun Y h => by
    induction Y with
    | nil => rfl
    | cons a Y ih =>
      rw [flatMap_cons, ih fun z m => h z (.tail _ m), filter_cons]
      cases q : S.holds x a
      · rw [((L.step (h a (.head _))).1 q).1]; rfl
      · rfl
  have last : ∀ y ∈ X, ∀ h ∈ S.outs y, S.ox x h ≠ [] → (∀ z ∈ X, ¬ S.sp h.1 z) → (X.filter (S.holds x)).getLast? = some y := fun y my h o v fr => by
    obtain ⟨j, ej⟩ := getElem?_of_mem (L.held my o v)
    have lj := (List.getElem?_eq_some_iff.1 ej).1
    rw [getLast?_eq_getElem?, ← ej]; congr 1
    refine Classical.byContradiction fun ne => ?_
    have e1 := getElem?_eq_getElem (show j + 1 < (X.filter (S.holds x)).length by omega)
    obtain ⟨s, hs⟩ := L.src (mem_of_getElem? e1); have m1 := (mem_filter.1 (mem_of_getElem? e1)).1
    obtain ⟨_, _, u⟩ := (L.path j y ej).2
    rcases (L.path _ _ e1).1 s hs with ⟨n, _⟩ | ⟨_, _, h', n, b, _, rfl, o'⟩ <;> cases n
    cases ej.symm.trans b; cases (sub_one u o v).2 h' o' hs.2; exact fr _ m1 (L.head _ m1 _ hs.1).1
  rw [e X fun _ => id]
  cases q : (X.filter (S.holds x)).getLast? with
  | none => exact ⟨_, by rw [getLast?_eq_none_iff.1 q]; rfl, fun y a h b c d => nomatch q.symm.trans (last y a h b c d)⟩
  | some u =>
    obtain ⟨f, w, g⟩ := (L.path _ u (getLast?_eq_getElem? ▸ q)).2
    rw [take_of_length_le (by omega)] at w
    exact ⟨f, w, fun y a h b c d => by cases q.symm.trans (last y a h b c d); exact ⟨(sub_one g b c).1, rfl, (sub_one g b c).2⟩⟩
/-- If the last holder y of x drops no root, and whoever spends one of its changes does so higher up and as a lead, then an
    unspent change of y has the leaf on x. -/
theorem Laws.keep {y} (e : (X.filter (S.holds x)).getLast? = some y) (f : S.full y) (c : ∀ h ∈ S.outs y, ∀ z ∈ X, S.sp h.1 z → S.t y < S.t z ∧ h ∈ S.leads z) :
    ∃ h ∈ S.outs y, S.ox x h ≠ [] ∧ ∀ z ∈ X, ¬ S.sp h.1 z := by
  obtain ⟨m, ho⟩ := mem_filter.1 (mem_of_getLast? e)
  obtain ⟨mid, s, _, p⟩ := L.loc y m
  have a := s.len (p := (S.key · == x)) fun u k => by rw [(L.nd y m).2.2.2 u k]
  have b := ((p f).filter (S.key · == x)).length_le
  obtain ⟨h, mh, n⟩ : ∃ h ∈ S.outs y, S.ox x h ≠ [] := Classical.byContradiction fun n => by
    rw [filter_flatMap, flatMap_eq_nil_iff.2 fun h k => Classical.byContradiction fun q => n ⟨h, k, q⟩, ← countP_eq_length_filter, a, countP_eq_length_filter] at b
    simp only [holds, fx, length_eq_zero_iff.1 (Nat.le_zero.1 b)] at ho; cases ho
  refine ⟨h, mh, n, fun z mz sp => ?_⟩
  obtain ⟨lt, ld⟩ := c h mh z mz sp
  have hz : z ∈ X.filter (S.holds x) := mem_filter.2 ⟨mz, by
    simp only [holds, pool, fx, filter_append, filter_flatMap, Bool.not_eq_true', isEmpty_eq_false_iff]
    exact fun q => n (flatMap_eq_nil_iff.1 (append_eq_nil_iff.1 q).1 h ld)⟩
  obtain ⟨r, er⟩ := getLast?_eq_some_iff.1 e
  have so := L.sorted.filter (S.holds x); rw [er] at so hz
  rcases mem_append.1 hz with q | q
  · have := (pairwise_append.1 so).2.2 z q y (.head _); omega
  · cases mem_singleton.1 q; omega
end KS
end LedgerRules.Safe
