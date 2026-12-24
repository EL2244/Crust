import Vrf.Transparency.Statement.Bytes.Text
/-! # A text parses in one way -/
namespace Vrf.Transparency.Bytes
open Common

/-- Of two words of a prefix code at the head of one string, neither is longer. -/
theorem cancel {α : Type} {c : α → Bytes} (h : ∀ a b, c a <+: c b → a = b) {a b : α} {r s : Bytes} (e : c a ++ r = c b ++ s) :
    a = b ∧ r = s := by
  obtain rfl : a = b := (List.prefix_or_prefix_of_prefix (List.prefix_append _ r) (e ▸ List.prefix_append _ s)).elim (h a b)
    fun p => (h b a p).symm
  exact ⟨rfl, List.append_cancel_left e⟩

/-! ## Numbers -/
def digit (c : Fin 256) : Bool := 48 ≤ c ∧ c ≤ 57
theorem decimal_eq (n : ℕ) : ∃ l : List ℕ, l ≠ [] ∧ (∀ d ∈ l, d < 10) ∧ Nat.ofDigits 10 l = n ∧
    decimal n = l.reverse.map fun d => .ofNat 256 (48 + d) := by
  unfold decimal; split
  · exact ⟨[0], by simp, by simp, by simp [*], rfl⟩
  · exact ⟨_, Nat.digits_ne_nil_iff_ne_zero.2 ‹_›, fun _ => Nat.digits_lt_base (by omega), Nat.ofDigits_digits .., rfl⟩
theorem decimal_digits (n : ℕ) : decimal n ≠ [] ∧ ∀ c ∈ decimal n, digit c := by
  obtain ⟨l, h1, h2, -, e⟩ := decimal_eq n
  refine ⟨by simpa [e], fun c m => ?_⟩
  rw [e] at m
  obtain ⟨d, m', rfl⟩ := List.mem_map.1 m
  exact (by decide : ∀ d < 10, digit (.ofNat 256 (48 + d))) d (h2 d (List.mem_reverse.1 m'))
theorem decimal_value (n : ℕ) : Nat.ofDigits 10 ((decimal n).reverse.map (·.val - 48)) = n := by
  obtain ⟨l, -, h2, h3, e⟩ := decimal_eq n
  rw [e, ← List.map_reverse, List.reverse_reverse, List.map_map, ← h3]
  congr 1
  exact (List.map_congr_left fun d m => (by decide : ∀ d < 10, (Fin.ofNat 256 (48 + d)).val - 48 = d) d (h2 d m)).trans (List.map_id' l)
/-- No digit comes first. -/
def Stops (r : Bytes) : Prop := r.takeWhile digit = []
theorem decimal_cancel {m n : ℕ} {r s : Bytes} (hr : Stops r) (hs : Stops s) (e : decimal m ++ r = decimal n ++ s) :
    m = n ∧ r = s := by
  have := congrArg (List.takeWhile digit) e
  rw [List.takeWhile_append_of_pos (decimal_digits m).2, List.takeWhile_append_of_pos (decimal_digits n).2, hr, hs,
    List.append_nil, List.append_nil] at this
  exact ⟨by rw [← decimal_value m, this, decimal_value], List.append_cancel_left (this ▸ e)⟩

/-! ## Names and bytes -/
theorem name_prefix (a b : Name) : ascii a.text ++ [39] <+: ascii b.text ++ [39] → a = b := by
  cases a <;> cases b <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide +kernel)
/-- The byte that an escape at the head of a string stands for. -/
def unescape (l : Bytes) : Fin 256 :=
  let unhex (c : Fin 256) := if c < 58 then c - 48 else c - 87
  let c := l.getD 1 0
  if l.getD 0 0 ≠ 92 then l.getD 0 0 else if c = 120 then 16 * unhex (l.getD 2 0) + unhex (l.getD 3 0) else
  if c = 116 then 9 else if c = 110 then 10 else if c = 114 then 13 else c
theorem unescape_escape {q : Fin 256} (h : q = 34 ∨ q = 39) (a : Fin 256) (t : Bytes) : unescape (escape q a ++ t) = a := by
  have : unescape (escape q a) = a ∧ (escape q a).length =
      if (escape q a).getD 0 0 ≠ 92 then 1 else if (escape q a).getD 1 0 = 120 then 4 else 2 := by
    rcases h with rfl | rfl <;> revert a <;> decide +kernel
  generalize escape q a = w at this
  obtain ⟨rfl, l⟩ := this
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> split_ifs at l <;> simp_all [unescape]
theorem escape_prefix {q : Fin 256} (h : q = 34 ∨ q = 39) (a b : Fin 256) : escape q a <+: escape q b → a = b := fun ⟨t, e⟩ => by
  rw [← unescape_escape h a t, e, ← List.append_nil (escape q b), unescape_escape h]
theorem escape_head {q : Fin 256} (h : q = 34 ∨ q = 39) (a : Fin 256) : ¬ [q] <+: escape q a ∧ escape q a ≠ [] := by
  rcases h with rfl | rfl <;> revert a <;> decide +kernel
theorem bytes_cancel {q : Fin 256} (h : q = 34 ∨ q = 39) {x y r s : Bytes}
    (e : x.flatMap (escape q) ++ q :: r = y.flatMap (escape q) ++ q :: s) : x = y ∧ r = s := by
  have no : ∀ a (l r s : Bytes), q :: r ≠ (a :: l).flatMap (escape q) ++ s := fun a l r s e => by
    obtain ⟨h1, h2⟩ := escape_head h a
    rw [List.flatMap_cons] at e
    generalize escape q a = w at *
    cases w
    · exact h2 rfl
    · cases e; simp at h1
  induction x generalizing y with
  | nil => cases y; exacts [⟨rfl, by simpa using e⟩, (no _ _ _ _ e).elim]
  | cons a x ih =>
    cases y with
    | nil => exact (no _ _ _ _ e.symm).elim
    | cons b y =>
      simp only [List.flatMap_cons, List.append_assoc] at e
      obtain ⟨rfl, e'⟩ := cancel (escape_prefix h) e
      exact (ih e').imp_left (congrArg _)
theorem quote_cases (x : Bytes) : quote x = 34 ∨ quote x = 39 := by unfold quote; split <;> simp

/-! ## Values -/
/-- The first byte tells the kind of a value. -/
def Py.kind : Py → Fin 256 | .int _ => 48 | .str _ => 39 | .bytes _ => 98 | .tup _ => 40 | .lst _ => 91
def kindOf (r : Bytes) : Fin 256 := if digit (r.headD 0) then 48 else r.headD 0
theorem kind_repr (a : Py) (r : Bytes) : kindOf (a.repr ++ r) = a.kind := by
  cases a with
  | int n =>
    obtain ⟨h1, h2⟩ := decimal_digits n
    rw [Py.repr]
    generalize decimal n = l at *
    cases l
    · exact (h1 rfl).elim
    · exact if_pos (h2 _ (by simp))
  | _ => rw [Py.repr]; rfl
/-- The end of a tuple or of a list comes first. -/
def Closes (r : Bytes) : Prop := ∃ t, r = 41 :: t ∨ r = 93 :: t ∨ r = 44 :: 41 :: t
theorem Closes.stops {r} (h : Closes r) : Stops r := by obtain ⟨t, rfl | rfl | rfl⟩ := h <;> rfl
theorem Closes.ne {r} (h : Closes r) (a : Py) (s) : r ≠ a.repr ++ s := fun e => by
  have := e ▸ kind_repr a s
  obtain ⟨t, rfl | rfl | rfl⟩ := h <;> cases a <;> cases this
theorem commas_cons (a : Py) (l : List Py) : Py.commas (a :: l) = a.repr ++ if l = [] then [] else 44 :: 32 :: Py.commas l := by
  cases l <;> simp [Py.commas]
mutual
theorem repr_cancel : ∀ (a b : Py) {r s : Bytes}, Stops r → Stops s → a.repr ++ r = b.repr ++ s → a = b ∧ r = s
  | a, b, r, s, hr, hs, e => by
    have k : a.kind = b.kind := by rw [← kind_repr a r, e, kind_repr]
    match a, b, k with
    | .int m, .int n, _ => exact (decimal_cancel hr hs e).imp_left (congrArg _)
    | .str m, .str n, _ =>
      simp only [Py.repr, List.cons_append, List.cons.injEq, true_and] at e
      exact (cancel (c := fun a : Name => ascii a.text ++ [39]) name_prefix e).imp_left (congrArg _)
    | .bytes x, .bytes y, _ =>
      simp only [Py.repr, List.cons_append, List.cons.injEq, true_and, List.append_assoc, List.nil_append] at e
      exact (bytes_cancel (quote_cases x) (e.1 ▸ e.2)).imp_left (congrArg _)
    | .tup l, .tup m, _ =>
      simp only [Py.repr, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at e
      obtain ⟨rfl, e'⟩ := commas_cancel l m (by split; exacts [⟨_, .inr (.inr rfl)⟩, ⟨_, .inl rfl⟩])
        (by split; exacts [⟨_, .inr (.inr rfl)⟩, ⟨_, .inl rfl⟩]) e
      exact ⟨rfl, List.append_cancel_left e'⟩
    | .lst l, .lst m, _ =>
      simp only [Py.repr, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at e
      obtain ⟨rfl, e'⟩ := commas_cancel l m ⟨_, .inr (.inl rfl)⟩ ⟨_, .inr (.inl rfl)⟩ e
      exact ⟨rfl, by simpa using e'⟩
theorem commas_cancel : ∀ (l m : List Py) {r s : Bytes}, Closes r → Closes s → Py.commas l ++ r = Py.commas m ++ s → l = m ∧ r = s
  | [], [], _, _, _, _, e => ⟨rfl, e⟩
  | [], b :: m, _, _, hr, _, e => (hr.ne b _ (by rwa [commas_cons, List.append_assoc] at e)).elim
  | a :: l, [], _, _, _, hs, e => (hs.ne a _ (by rw [commas_cons, List.append_assoc] at e; exact e.symm)).elim
  | a :: l, b :: m, r, s, hr, hs, e => by
    rw [commas_cons, commas_cons, List.append_assoc, List.append_assoc] at e
    replace e := repr_cancel a b (by split; exacts [hr.stops, rfl]) (by split; exacts [hs.stops, rfl]) e
    obtain ⟨rfl, e⟩ := e
    split_ifs at e with h1 h2 h2
    · exact ⟨by rw [h1, h2], e⟩
    · obtain ⟨t, rfl | rfl | rfl⟩ := hr <;> simp at e
    · obtain ⟨t, rfl | rfl | rfl⟩ := hs <;> simp at e
    · simp only [List.cons_append, List.cons.injEq, true_and] at e
      exact (commas_cancel l m hr hs e).imp_left (congrArg _)
end

/-! ## Points -/
theorem ints_inj {a b : List ℕ} : ints a = ints b ↔ a = b := List.map_inj_right fun _ _ h => by cases h; rfl
theorem pair_iff {a b : ℕ × ℕ} : pair a = pair b ↔ a = b := by simp [pair, Prod.ext_iff]
theorem pairs_inj {a b : List (ℕ × ℕ)} : a.map pair = b.map pair ↔ a = b := List.map_inj_right fun _ _ => pair_iff.1
theorem spread_injective : Function.Injective spread := fun a b h => by
  have e : ∀ x, Nat.digits 256 (spread x) = Nat.digits 2 x := fun x => Nat.digits_ofDigits _ (by omega) _
    (fun d m => (Nat.digits_lt_base (by omega) m).trans (by omega)) fun h => Nat.getLast_digit_ne_zero 2 (Nat.digits_ne_nil_iff_ne_zero.1 h)
  exact Nat.digits_inj_iff.1 (by rw [← e, h, e])
theorem spreads_inj {a b : List ℕ} : a.map spread = b.map spread ↔ a = b := List.map_inj_right fun _ _ h => spread_injective h
theorem nodes_inj {a b : List Node} : (a.map fun n => Py.tup (ints [n.kind, n.left, n.right, n.depth])) =
    (b.map fun n => Py.tup (ints [n.kind, n.left, n.right, n.depth])) ↔ a = b :=
  List.map_inj_right fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simpa [ints_inj] using h
theorem py_inj {a b : Stmt} : a.py = b.py ↔ a = b := by
  cases a <;> cases b <;> simp only [Stmt.py, pair_iff] <;> simp [pairs_inj, pair_iff, and_assoc] <;> simp [pair]
theorem args_injective : Function.Injective Pt.args := fun a b h => by
  cases a <;> cases b <;> simp only [Pt.args, Sum.inr.injEq, List.cons.injEq, Py.str.injEq, reduceCtorEq, false_and] at h <;>
    simp_all [ints_inj, pair_iff, pairs_inj, spreads_inj, nodes_inj, py_inj] <;> simp [ints] at h
theorem text_injective : Function.Injective Pt.text := fun _ _ h => args_injective <|
  Function.Injective.sumMap Function.injective_id (fun l m e => by
    have := (repr_cancel (.tup l) (.tup m) (r := []) (s := []) rfl rfl (by simpa using e)).1
    cases this; rfl) h
end Vrf.Transparency.Bytes
