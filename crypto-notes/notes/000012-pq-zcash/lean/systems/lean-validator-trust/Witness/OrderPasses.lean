import Witness.OrderFacts
import Validator.StepBounds
/-! The order in which the payer defines its bits passes the test tri. It reads no file. -/
namespace ByteValidator.Order
open Src Row ApprovalTable.Closed
attribute [local irreducible] table row
/-! The search for ranks, under a height. -/
section
variable {o : Array (Option Fop)} {ρ : Nat → Nat}
/-- A rank that is set stands above the ranks of the bits read, and these are set if they have an owner. -/
def Good (o : Array (Option Fop)) (m : Array Nat) : Prop := m.size = 819201 ∧ ∀ i : Nat, m[i]! ≠ 0 → ∃ p, o.getD i none = some p ∧
  ∀ b ∈ p.reads, m[aix b]! < m[i]! ∧ (o.getD (aix b) none = none ∨ m[aix b]! ≠ 0)
/-- m' keeps the ranks of m, and adds ranks only below the height k. -/
def Keeps (ρ : Nat → Nat) (k : Nat) (m m' : Array Nat) : Prop := ∀ i : Nat, m'[i]! = m[i]! ∨ m[i]! = 0 ∧ ρ i < k
theorem Keeps.trans {k m m' m''} (a : Keeps ρ k m m') (b : Keeps ρ k m' m'') : Keeps ρ k m m'' := fun i => by
  rcases a i with x | x <;> rcases b i with y | y
  exacts [.inl (y.trans x), .inr ⟨x ▸ y.1, y.2⟩, .inr x, .inr x]
theorem Keeps.set {k m m'} {i : Nat} (a : Keeps ρ k m m') (h : m[i]! ≠ 0) : m'[i]! ≠ 0 := by
  rcases a i with x | x
  exacts [x ▸ h, absurd x.1 h]
theorem fold_ok {f k} (H : ∀ m a, Good o m → ρ (aix a) < k → Good o (rank o f m a) ∧ Keeps ρ k m (rank o f m a) ∧ (o.getD (aix a) none = none ∨ (rank o f m a)[aix a]! ≠ 0)) :
    ∀ (l : List Atom) m, Good o m → (∀ a ∈ l, ρ (aix a) < k) → Good o (l.foldl (rank o f) m) ∧ Keeps ρ k m (l.foldl (rank o f) m) ∧
      ∀ a ∈ l, o.getD (aix a) none = none ∨ (l.foldl (rank o f) m)[aix a]! ≠ 0
  | [], _, g, _ => ⟨g, fun _ => .inl rfl, nofun⟩
  | a :: l, m, g, h => by
    obtain ⟨x, y, z⟩ := H m a g (h a (.head _))
    obtain ⟨u, v, w⟩ := fold_ok H l _ x fun b i => h b (.tail _ i)
    exact ⟨u, y.trans v, List.forall_mem_cons.2 ⟨z.imp_right v.set, w⟩⟩
theorem le_fold {m : Array Nat} : ∀ (l : List Atom) v, v ≤ l.foldl (fun v b => max v m[aix b]!) v ∧ ∀ b ∈ l, m[aix b]! ≤ l.foldl (fun v b => max v m[aix b]!) v
  | [], _ => ⟨Nat.le_refl _, nofun⟩
  | a :: l, v => have ⟨x, y⟩ := le_fold l (max v m[aix a]!)
    ⟨(Nat.le_max_left ..).trans x, List.forall_mem_cons.2 ⟨(Nat.le_max_right ..).trans x, y⟩⟩
theorem put_get {a : Array Nat} {v u x : Nat} (h : v < a.size) : (a.set! v x)[u]! = if u = v then x else a[u]! := by
  by_cases e : u = v
  · subst e; simp [h]
  · rw [if_neg e]; simp [getElem!_def, Array.getElem?_setIfInBounds_ne (Ne.symm e)]
theorem rank_ok (sz : o.size = 819200) (d : ∀ i p, o.getD i none = some p → ∀ b ∈ p.reads, ρ (aix b) < ρ i) : ∀ f k m a, Good o m → ρ (aix a) < f → ρ (aix a) < k →
    Good o (rank o f m a) ∧ Keeps ρ k m (rank o f m a) ∧ (o.getD (aix a) none = none ∨ (rank o f m a)[aix a]! ≠ 0)
  | f + 1, _, m, a, g, h, hk => by
    rw [rank]
    generalize aix a = i at *
    split
    · exact ⟨g, fun _ => .inl rfl, .inr ‹_›⟩
    rename_i z; have z : m[i]! = 0 := Decidable.not_not.1 z
    split
    · exact ⟨g, fun _ => .inl rfl, .inl ‹_›⟩
    rename_i p e
    obtain ⟨x, y, w⟩ := fold_ok (f := f) (k := ρ i) (fun m b g l => rank_ok sz d f _ m b g (by omega) l) p.reads m g (d i p e)
    dsimp only
    generalize p.reads.foldl (rank o f) m = n at *
    have li : i < n.size := by
      have : i < o.size := by by_contra c; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at e; cases e
      rw [x.1]; omega
    have ni : n[i]! = 0 := by rcases y i with t | t; exacts [t.trans z, absurd t.2 (Nat.lt_irrefl _)]
    refine ⟨⟨by simpa using x.1, fun j t => ?_⟩, fun j => ?_, .inr (by rw [put_get li, if_pos rfl]; omega)⟩
    · by_cases c : j = i
      · subst c
        refine ⟨p, e, fun b r => ?_⟩
        have ne : aix b ≠ j := fun c => by have := d j p e b r; rw [c] at this; omega
        rw [put_get li, put_get li, if_neg ne, if_pos rfl]
        exact ⟨Nat.lt_succ_of_le ((le_fold _ _).2 b r), w b r⟩
      · rw [put_get li, if_neg c] at t
        obtain ⟨q, s, u⟩ := x.2 j t
        refine ⟨q, s, fun b r => ?_⟩
        have ne : aix b ≠ i := fun c => by have := (u b r).2; rw [c, e] at this; exact this.elim nofun (· ni)
        rw [put_get li, put_get li, if_neg ne, if_neg c]; exact u b r
    · rw [put_get li]; split
      · subst j; exact .inr ⟨z, hk⟩
      · exact (y j).imp_right fun t => ⟨t.1, by omega⟩
end
theorem own_get {a : Array (Option Fop)} {v u x} (h : v < a.size) : (a.set! v x).getD u none = if u = v then x else a.getD u none := by
  by_cases e : u = v
  · subst e; simp [h]
  · rw [if_neg e]; simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm e)]
theorem owns_ok {W : Nat → Fop} : ∀ (S : List (Atom × Fop)) (o : Array (Option Fop)), o.size = 819200 → (∀ z ∈ S, aix z.1 < 819200 ∧ z.2 = W (aix z.1)) →
    let o' := S.foldl (fun o z => o.set! (aix z.1) (some z.2)) o
    o'.size = 819200 ∧ ∀ i, (o'.getD i none = o.getD i none ∧ ∀ z ∈ S, aix z.1 ≠ i) ∨ o'.getD i none = some (W i) ∧ ∃ z ∈ S, aix z.1 = i
  | [], _, s, _ => ⟨s, fun _ => .inl ⟨rfl, nofun⟩⟩
  | z :: S, o, s, h => by
    obtain ⟨a, b⟩ := h z (.head _)
    obtain ⟨x, y⟩ := owns_ok S (o.set! (aix z.1) (some z.2)) (by simpa using s) fun z m => h z (.tail _ m)
    refine ⟨x, fun i => ?_⟩
    rcases y i with ⟨u, v⟩ | ⟨u, w, v, t⟩
    · rw [own_get (by omega)] at u
      split at u
      · subst i; exact .inr ⟨u.trans (congrArg _ b), z, .head _, rfl⟩
      · exact .inl ⟨u, List.forall_mem_cons.2 ⟨Ne.symm ‹_›, v⟩⟩
    · exact .inr ⟨u, w, .tail _ v, t⟩
/-- A step that may stand in the list: what it defines, by which rule, and that it reads lower bits. -/
def Fine (W : Nat → Fop) (ρ : Nat → Nat) (z : Atom × Fop) : Prop := isCell z.1.1 = true ∧ g0 z.1 = true ∧ aix z.1 < 819200 ∧ z.2 = W (aix z.1) ∧
  ∀ b ∈ z.2.reads, g0 b = true ∧ ρ (aix b) < ρ (aix z.1)
theorem tri_of {W ρ S} (lt : ∀ i, ρ i < 100000) (h : ∀ z ∈ S, Fine W ρ z) : tri S = true := by
  obtain ⟨sz, ow⟩ := owns_ok (W := W) S (.replicate 819200 none) Array.size_replicate fun z m => ⟨(h z m).2.2.1, (h z m).2.2.2.1⟩
  have no : ∀ i, (Array.replicate 819200 (none : Option Fop)).getD i none = none := fun i => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  rw [tri, ranks, ← List.foldl_map (f := Prod.fst) (g := rank (owns S) 100000)]
  rw [← owns] at sz ow
  generalize owns S = o at *
  have me : ∀ z ∈ S, o.getD (aix z.1) none = some z.2 := fun z m => (ow _).elim (fun t => absurd rfl (t.2 z m)) fun t => t.1.trans (congrArg _ (h z m).2.2.2.1.symm)
  have d : ∀ i p, o.getD i none = some p → ∀ b ∈ p.reads, ρ (aix b) < ρ i := fun i p e b r => by
    rcases ow i with t | ⟨_, z, m, rfl⟩
    · rw [t.1, no] at e; cases e
    · rw [me z m] at e; cases e; exact ((h z m).2.2.2.2 b r).2
  have g : Good o (.replicate 819201 0) := ⟨Array.size_replicate, fun i t => absurd (by rw [getElem!_def, Array.getElem?_replicate]; split <;> simp_all) t⟩
  obtain ⟨x, -, y⟩ := fold_ok (f := 100000) (k := 100000) (fun m a g l => rank_ok sz d _ _ m a g l l) (S.map Prod.fst) _ g fun a _ => lt _
  generalize (S.map Prod.fst).foldl (rank o 100000) (.replicate 819201 0) = m at *
  refine List.all_eq_true.2 fun z i => ?_
  obtain ⟨a, b, c, -, e⟩ := h z i
  obtain ⟨p, s, t⟩ := x.2 _ ((y _ (List.mem_map_of_mem i)).resolve_left (by rw [me z i]; nofun))
  rw [me z i] at s; cases s
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨a, b⟩, c⟩, me z i⟩, fun r u => ⟨(e r u).1, (t r u).1⟩⟩

/-! What the facts say. -/
theorem every_ok {α} {p : α → Bool} : ∀ {l}, every p l = true → ∀ a ∈ l, p a = true
  | _ :: l, h => have ⟨x, y⟩ := Bool.and_eq_true_iff.1 (show (every p l && p _) = true from h); List.forall_mem_cons.2 ⟨y, every_ok x⟩
  | [], _ => nofun
theorem look_mem {x} : ∀ l, (look l x = ⟨0, 0, 0, 0, 0⟩ ∧ ∀ t ∈ l, ¬ (t.a ≤ x ∧ x < t.e)) ∨ look l x ∈ l ∧ (look l x).a ≤ x ∧ x < (look l x).e
  | [] => .inl ⟨rfl, nofun⟩
  | t :: l => by
    have e : look (t :: l) x = bif Nat.ble t.a x && Nat.blt x t.e then t else look l x := rfl
    rw [e]
    cases c : Nat.ble t.a x && Nat.blt x t.e
    · have : ¬ (t.a ≤ x ∧ x < t.e) := by simpa [Nat.ble_eq, Nat.blt_eq, ← Bool.not_eq_true] using c
      exact (look_mem l).imp (fun h => ⟨h.1, List.forall_mem_cons.2 ⟨this, h.2⟩⟩) fun h => ⟨.tail _ h.1, h.2⟩
    · exact .inr ⟨.head _, by simpa [Nat.ble_eq, Nat.blt_eq] using c⟩
theorem Run.mono (t : Run) {x y} (h : x ≤ y) : t.at x ≤ t.at y := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)) _
theorem row_top : row 512 = [] := by decide +kernel
theorem ht_top : ht 819200 = 0 := by rw [ht, show 819200 / 1600 = 512 from rfl, row_top]; rfl
theorem row_nil {r} (h : 512 ≤ r) : row r = [] := by
  have : table.length = 16 := by decide +kernel
  unfold row; rw [List.getD_eq_default (l := table) _ (by omega)]; rfl
theorem ht_lt (x) : ht x < 100000 := by
  unfold ht
  rcases look_mem (x := x % 1600) (row (x / 1600)) with h | h
  · rw [h.1]; show 0 + 0 * _ < _; omega
  · by_cases c : x / 1600 < 512
    · have := every_ok (all_ok small _ (Nat.zero_le _) (by omega)) _ h.1
      exact (Run.mono _ h.2.2.le).trans_lt (Nat.blt_eq ▸ this)
    · rw [row_nil (by omega)] at h; cases h.1
theorem g0_down {h a i t y x e} (g : g0 (cell h a i t y, e - 1) = true) (l : x < e) : g0 (cell h a i t y, x) = true ∧ x < 1600 ∧ 8 * a + 2 * i + t < 512 := by
  simp only [g0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at g ⊢
  exact ⟨⟨g.1, by omega⟩, by omega, by omega⟩
theorem ht_cell {h a i t y x} (l : x < 1600) : ht (aix (cell h a i t y, x)) = (look (row (8 * a + 2 * i + t)) x).at x ∧ part (aix (cell h a i t y, x)) = (look (row (8 * a + 2 * i + t)) x).p := by
  rw [ht, part, aix, show (1600 * (8 * a + 2 * i + t) + x) / 1600 = 8 * a + 2 * i + t by omega, show (1600 * (8 * a + 2 * i + t) + x) % 1600 = x by omega]
  exact ⟨rfl, rfl⟩
/-- The bit may be read, and stands below k. -/
def Lo (k : Nat) (b : Atom) : Prop := g0 b = true ∧ ht (aix b) < k
theorem low_ok {r s e k x} (h : low r s e k = true) (a : s ≤ x) (b : x < e) : Lo k (r, x) := by
  obtain ⟨k0, h⟩ := Bool.and_eq_true_iff.1 h
  rw [Nat.blt_eq] at k0
  cases r with
  | cell _ _ _ _ _ =>
    obtain ⟨g, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨u, v, -⟩ := g0_down g b
    refine ⟨u, (ht_cell v).1 ▸ ?_⟩
    rcases look_mem (x := x) (row _) with t | t
    · rw [t.1]; show 0 + 0 * _ < _; omega
    · have := every_ok h _ t.1
      simp only [off, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at this
      exact (Run.mono _ (by omega)).trans_lt (this.resolve_left (by omega))
  | _ => exact ⟨rfl, ht_top.trans_lt k0⟩
/-- The bit may be defined, belongs to part p, and stands at k or above. -/
def Hi (p k : Nat) (b : Atom) : Prop := isCell b.1 = true ∧ g0 b = true ∧ aix b < 819200 ∧ part (aix b) = p ∧ k ≤ ht (aix b)
theorem high_ok {r s e p k x} (h : high r s e p k = true) (a : s ≤ x) (b : x < e) : Hi p k (r, x) := by
  cases r with
  | cell _ _ _ _ _ =>
    obtain ⟨g, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨g, c⟩ := Bool.and_eq_true_iff.1 g
    obtain ⟨u, v, w⟩ := g0_down g b
    refine ⟨rfl, u, by rw [aix]; omega, ?_⟩
    rw [(ht_cell v).1, (ht_cell v).2]
    rcases look_mem (x := x) (row _) with t | t
    · simp only [List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at c
      obtain ⟨q, m, c⟩ := c
      exact absurd ⟨by omega, by omega⟩ (t.2 q m)
    · have := every_ok h _ t.1
      simp only [off, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at this
      have := this.resolve_left (by omega)
      exact ⟨this.1, this.2.trans (Run.mono _ a)⟩
  | _ => cases h
theorem one_lo {k} (h : 0 < k) : Lo k (one, 0) := ⟨rfl, ht_top.trans_lt h⟩
theorem kat_lo {k w b} (h : 0 < k) : ∀ a ∈ kat w b, Lo k a := by unfold kat; split <;> simp [one_lo h]
theorem src_ok {j n k s i} (h : src j n k s = true) (a : j ≤ i) (b : i < n) : ∀ x ∈ s.at i, Lo k x := by
  cases s with
  | cp r s => exact List.forall_mem_singleton.2 (low_ok h (by omega) (by omega))
  | cut r s m => rw [Src.at]; split; exacts [List.forall_mem_singleton.2 (low_ok h (by omega) (by omega)), nofun]
  | bc r s => exact List.forall_mem_singleton.2 (low_ok h (by omega) (by omega))
  | pre r s => exact List.forall_mem_map.2 fun t m => have := List.mem_range.1 m; low_ok h (by omega) (by omega)
  | nm r s => cases h
  | k w => exact kat_lo (Nat.blt_eq ▸ h)
/-- The list of atoms that defines bit x of the AES row n. -/
def aesAt (n x : Nat) : List Atom := let j := 4 * (n % 2) + x % 4; let i := 4 * (x % 16 / 4) + x % 64 / 16
  if n = 59 then rndF 13 ((x - 256) / 128) ((x - 256) % 128 / 8) (x % 8) else if 1024 ≤ x then (keyF (n / 2 - 1) ((x - 1024) / 8)).getD 1 (fun _ => []) (x % 8)
  else if n = 28 then (keyF (x % 64 / 4) (x % 4)).getD 0 (fun _ => []) (x / 64) else if n < 2 then fstF j i (x / 64) else rndF (n / 2 - 1) j i (x / 64)
def start (f : Fact) : Nat := match f.2 with
  | cp r s :: _ => aix (r, s)
  | _ => 0
/-- The rule for bit number x of part p. -/
def rule (p x : Nat) : Fop := let r := x / 1600; let n := x % 1600
  if p = 1000 then .lin (aesAt (r / 8) n).tail else if p = 1001 then .lin (placeF (n - 528)).tail else if p = 1002 then .out (bx (r / 4) 0) 1088 (n - 1088)
  else if p = 1003 then .out (bx (r / 4) 0) 1600 n else if p = 1004 then .and (an (r / 8 - 30), n - 1024) (an (r / 8 - 30), n - 512)
  else if p = 1005 then .inv (r / 8) (n % 64) ((n - 512) / 64) else let f := defF.getD p (0, []); .lin (f.at (x - start f)).tail
abbrev Ok := Fine (fun x => rule (part x) x) ht
theorem ok_of {p k a q} (h : Hi p k a) (e : q = rule p (aix a)) (r : ∀ b ∈ q.reads, Lo k b) : Ok (a, q) :=
  ⟨h.1, h.2.1, h.2.2.1, e.trans (congrArg (rule · _) h.2.2.2.1.symm), fun b m => ⟨(r b m).1, (r b m).2.trans_le h.2.2.2.2⟩⟩
def step (l : List Atom) : Atom × Fop := (l.headD (one, 0), .lin l.tail)
attribute [local irreducible] defF
theorem piece_ok {f : Fact} {p j n i} (e : defF[p]? = some f) (h : piece f p j n = true) (a : j ≤ i) (b : i < n) : Ok (step (f.at i)) := by
  have lp : p < 544 := count ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨m, l⟩ := f
  match l, h with
  | cp r s :: l, h =>
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 h
    have x := high_ok x (show s + j ≤ s + i by omega) (by omega)
    refine ok_of (a := (r, s + i)) x ?_ fun t u => ?_
    · have : aix (r, s + i) - aix (r, s) = i := by
        cases r with
        | cell => rw [aix, aix]; omega
        | _ => cases x.1
      rw [rule, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), List.getD_eq_getElem?_getD, e]
      exact congrArg (fun i => Fop.lin (Fact.at (m, cp r s :: l) i).tail) this.symm
    · obtain ⟨c, v, w⟩ := List.mem_flatMap.1 (show t ∈ l.flatMap (·.at i) from u)
      exact src_ok (every_ok y c v) a b t w
theorem fact_ok {f} (m : f ∈ defF) {i} (l : i < f.1) : Ok (step (f.at i)) := by
  obtain ⟨p, e⟩ := List.mem_iff_getElem?.1 m
  have lp : p < 544 := count ▸ (List.getElem?_eq_some_iff.1 e).1
  have h := every_ok (facts (p / 32) (by omega)) (f, p) (List.mem_iff_getElem?.2 ⟨p % 32, by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 32 * (p / 32) + p % 32 = p by omega, List.getElem?_zipIdx, e, Nat.zero_add]; rfl⟩)
  rcases Bool.or_eq_true_iff.1 h with h | h
  exacts [piece_ok e h (Nat.zero_le _) l, piece_ok e (all_ok h i (Nat.zero_le _) (l.trans_eq (Nat.zero_add _).symm)) (Nat.le_refl _) (Nat.lt_succ_self _)]

/-! The bytes of AES. -/
def LoB (k : Nat) (y : SB) : Prop := ∀ u < 8, ∀ a ∈ y u, Lo k a
namespace LoB
variable {k : Nat} {a b : SB}
theorem add (x : LoB k a) (y : LoB k b) : LoB k (a.add b) := fun u l => List.forall_mem_append.2 ⟨x u l, y u l⟩
theorem cst (h : 0 < k) (c) : LoB k (.cst c) := fun _ _ => kat_lo h
theorem x2 (x : LoB k a) : LoB k a.x2 := fun u l => List.forall_mem_append.2 ⟨by split; exacts [nofun, x _ (by omega)], by split; exacts [x 7 (by omega), nofun]⟩
theorem aff (h : 0 < k) (x : LoB k a) : LoB k a.aff := fun u l => by
  simp only [SB.aff, List.forall_mem_append]
  exact ⟨x u l, x _ (by omega), x _ (by omega), x _ (by omega), x _ (by omega), kat_lo h⟩
theorem ln {n z} (h : lowL n z k = true) : LoB k (lnB n z) := fun u l =>
  List.forall_mem_singleton.2 (low_ok (all_ok h u (Nat.zero_le _) (by omega)) (Nat.le_refl _) (Nat.lt_succ_self _))
theorem rk {r i} (h : lowK r i k = true) : LoB k (rkB r i) := fun u l => by
  unfold lowK at h; unfold rkB; split <;> rename_i c
  · rw [if_pos c] at h; exact List.forall_mem_singleton.2 (low_ok h (by omega) (by omega))
  · rw [if_neg c] at h; exact List.forall_mem_singleton.2 (low_ok h (by omega) (by omega))
theorem pos {r i} (h : lowK r i k = true) : 0 < k := by
  unfold lowK at h; split at h <;> exact Nat.blt_eq ▸ (Bool.and_eq_true_iff.1 h).1
theorem col {r t w} (x : ∀ c < 4, LoB k (rkB r (4 * c + w))) (y : LoB k t) : ∀ c < 4, LoB k (kcolB r t w c)
  | 0, h => by have := x 0 h; rw [Nat.mul_zero, Nat.zero_add] at this; exact this.add y
  | c + 1, h => (x _ h).add (col x y c (by omega))
end LoB
theorem dm {r x} (h : x < 1600) : (1600 * r + x) / 1600 = r ∧ (1600 * r + x) % 1600 = x := by omega
theorem aix_ar (n x) : aix (ar n, x) = 1600 * (8 * n + 1) + x := rfl
theorem aes_ok {n x k} {l : List Atom} (h : Hi 1000 k (ar n, x)) (e : (ar n, x) :: l = aesAt n x) (r : ∀ b ∈ l, Lo k b) : Ok (step ((ar n, x) :: l)) := by
  have := (g0_down (e := x + 1) h.2.1 (Nat.lt_succ_self _)).2.1
  refine ok_of (a := (ar n, x)) h ?_ r
  rw [rule, if_pos rfl, aix_ar, (dm this).1, (dm this).2, show (8 * n + 1) / 8 = n by omega, ← e]
theorem highL_ok {n z p k u} (h : highL n z p k = true) (l : u < 8) : Hi p k (ar n, 64 * u + z) :=
  high_ok (all_ok h u (Nat.zero_le _) (by omega)) (Nat.le_refl _) (Nat.lt_succ_self _)
theorem pair {p : Nat → Nat → Bool} {w n a b} (h : all (fun n => p (n / w) (n % w)) 0 n = true) (x : b < w) (y : w * a + b < n) : p a b = true := by
  have := all_ok h (w * a + b) (Nat.zero_le _) (by omega)
  rwa [Nat.mul_add_div (by omega), Nat.div_eq_of_lt x, Nat.mul_add_mod, Nat.mod_eq_of_lt x] at this
attribute [local irreducible] rndF fstF
theorem key_ok {r i u} (a : r < 13) (b : i < 16) (c : u < 8) : ∀ y ∈ keyF r i, Ok (step (y u)) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (pair keysA (Nat.mod_lt i (by omega)) (show 4 * r + i % 4 < 52 by omega))
  obtain ⟨z, w⟩ := Bool.and_eq_true_iff.1 (pair keysB b (show 16 * r + i < 208 by omega))
  obtain ⟨w, v⟩ := Bool.and_eq_true_iff.1 w
  have v := fun c (l : c < 4) => all_ok v c (Nat.zero_le _) (by omega)
  refine List.forall_mem_cons.2 ⟨aes_ok (highL_ok x c) ?_ (LoB.rk y u c), List.forall_mem_singleton.2 ?_⟩
  · rw [aesAt, if_neg (by omega), if_neg (by omega), if_pos rfl, show (64 * u + (4 * r + i % 4)) % 64 / 4 = r by omega,
      show (64 * u + (4 * r + i % 4)) % 4 = i % 4 by omega, show (64 * u + (4 * r + i % 4)) / 64 = u by omega, keyF, Nat.mod_mod]; rfl
  · have k0 := LoB.pos (v 0 (by omega))
    have e : ∀ t : SB, ((rkB (r + 2) i).add t) u = (ar (2 * r + 2), 1024 + 8 * i + u) :: t u := fun t => by
      rw [rkB, if_neg (by omega), show 2 * (r + 2) - 2 = 2 * r + 2 by omega]; rfl
    rw [e]
    refine aes_ok (high_ok z (by omega) (by omega)) ?_ (LoB.col (fun c l => .rk (v c l)) (((LoB.ln w).aff k0).add (.cst k0 _)) _ (by omega) u c)
    rw [aesAt, if_neg (show ¬ 2 * r + 2 = 59 by omega), if_pos (show 1024 ≤ 1024 + 8 * i + u by omega), show (2 * r + 2) / 2 - 1 = r by omega, show (1024 + 8 * i + u - 1024) / 8 = i by omega,
      show (1024 + 8 * i + u) % 8 = u by omega, ← e]; rfl
theorem z_back {n j i u} (b : i < 16) (c : j < 8) (e : n % 2 = j / 4) : 64 * u + zOf j i - 64 * u < 64 ∧ 4 * (n % 2) + (64 * u + zOf j i) % 4 = j ∧
    4 * ((64 * u + zOf j i) % 16 / 4) + (64 * u + zOf j i) % 64 / 16 = i ∧ (64 * u + zOf j i) / 64 = u := by
  have : ∀ j < 8, ∀ i < 16, zOf j i < 64 ∧ zOf j i % 4 = j % 4 ∧ 4 * (zOf j i % 16 / 4) + zOf j i / 16 = i := by decide
  obtain ⟨x, y, w⟩ := this j c i b
  generalize zOf j i = z at *
  rw [show (64 * u + z) % 16 = z % 16 by omega, show (64 * u + z) % 64 = z by omega]; omega
theorem first_ok {j i u} (a : j < 8) (b : i < 16) (c : u < 8) : Ok (step (fstF j i u)) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (pair firsts b (show 16 * j + i < 128 by omega))
  have e : fstF j i u = (ar (j / 4), 64 * u + zOf j i) :: ((rkB 0 i).add (.cst (blk j)[i]!)) u := by
    rw [fstF, stB, if_neg (by omega), Nat.mul_zero, Nat.zero_add]; rfl
  rw [e]
  refine aes_ok (highL_ok x c) ?_ (((LoB.rk y).add (.cst (LoB.pos y) _)) u c)
  obtain ⟨p, q, s, t⟩ := z_back (n := j / 4) (u := u) b a (by omega)
  rw [aesAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), q, s, t, e]
theorem round_ok {r j i u} (a : j < 8) (b : i < 16) (c : u < 8) (d : r < 14 - j / 7) : Ok (step (rndF r j i u)) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (pair (rounds r (by omega)) b (show 16 * j + i < _ by split <;> omega))
  obtain ⟨y, w⟩ := Bool.and_eq_true_iff.1 y
  generalize (if r = 13 then hAt _ _ else _) = k at x y w
  have k0 := LoB.pos y
  have s : ∀ i, LoB k (subB8 r j i) := fun i => LoB.aff k0 fun u l => List.forall_mem_singleton.2 (low_ok w (by omega) (by unfold zOf; omega))
  obtain ⟨l, e, lo⟩ : ∃ l : SB, rndF r j i = (stB (r + 1) j i).add l ∧ LoB k l := ⟨_, by rw [rndF], (LoB.rk y).add (by
    split; exacts [s _, ((s _).add (s _)).x2.add ((s _).add ((s _).add (s _)))])⟩
  by_cases g : r = 13
  · subst g
    have e' : rndF 13 j i u = (ar 59, 256 + 128 * j + 8 * i + u) :: l u := by rw [e, stB, if_pos rfl]; rfl
    rw [if_pos rfl] at x; rw [e']
    refine aes_ok (high_ok x (by omega) (by omega)) ?_ (lo u c)
    rw [aesAt, if_pos rfl, show (256 + 128 * j + 8 * i + u - 256) / 128 = j by omega, show (256 + 128 * j + 8 * i + u - 256) % 128 / 8 = i by omega,
      show (256 + 128 * j + 8 * i + u) % 8 = u by omega, e']
  · have e' : rndF r j i u = (ar (2 * (r + 1) + j / 4), 64 * u + zOf j i) :: l u := by rw [e, stB, if_neg (by omega)]; rfl
    rw [if_neg g] at x; rw [e']
    refine aes_ok (highL_ok x c) ?_ (lo u c)
    obtain ⟨p, q, s, t⟩ := z_back (n := 2 * (r + 1) + j / 4) (u := u) b a (by omega)
    rw [aesAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), q, s, t, show (2 * (r + 1) + j / 4) / 2 - 1 = r by omega, e']

/-! The other steps. -/
theorem place_ok {d} (h : d < 5) : Ok (step (placeF d)) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 places
  refine ok_of (a := (bx 2 3, 528 + d)) (high_ok x (by omega) (by omega)) ?_ (List.forall_mem_map.2 fun n m => ?_)
  · rw [rule, if_neg (by omega), if_pos rfl, show aix (bx 2 3, 528 + d) % 1600 - 528 = d by show (1600 * 11 + (528 + d)) % 1600 - 528 = d; omega]
  · have := List.mem_range.1 (List.mem_filter.1 m).1
    exact low_ok y (by omega) (by omega)
theorem aix_bx (b s x) : aix (bx b s, x) = 1600 * (4 * b + s) + x := by rw [bx, aix]; omega
theorem outA_ok {b j} (h : b < 118) (l : j < 512) : Ok ((bx b 0, 1088 + j), .out (bx b 0) 1088 j) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (all_ok outsA b (by omega) (by omega))
  refine ok_of (high_ok x (by omega) (by omega)) ?_ (List.forall_mem_map.2 fun n m => low_ok y (by omega) (List.mem_range.1 m))
  rw [rule, if_neg (by omega), if_neg (by omega), if_pos rfl, aix_bx, (dm (by omega)).1, (dm (by omega)).2, show (4 * b + 0) / 4 = b by omega, Nat.add_sub_cancel_left]
theorem outB_ok {q j} (h : q < 10) (l : j < 1600) : Ok ((bx (118 + q) 3, j), .out (bx (118 + q) 0) 1600 j) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (all_ok outsB q (by omega) (by omega))
  refine ok_of (high_ok x (by omega) l) ?_ (List.forall_mem_map.2 fun n m => low_ok y (by omega) (List.mem_range.1 m))
  rw [rule, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, aix_bx, (dm l).1, (dm l).2, show (4 * (118 + q) + 3) / 4 = 118 + q by omega]
theorem and_ok {r n} (h : r < 29) (l : n < 512) : Ok ((an r, 1024 + n), .and (an r, n) (an r, 512 + n)) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (all_ok (ands r h) n (by omega) (by omega))
  obtain ⟨y, w⟩ := Bool.and_eq_true_iff.1 y
  refine ok_of (high_ok x (by omega) (by omega)) ?_ (List.forall_mem_cons.2 ⟨low_ok y (by omega) (by omega), List.forall_mem_singleton.2 (low_ok w (by omega) (by omega))⟩)
  rw [rule, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, show aix (an r, 1024 + n) = 1600 * (8 * (30 + r) + 1) + (1024 + n) from rfl,
    (dm (by omega)).1, (dm (by omega)).2, show (8 * (30 + r) + 1) / 8 - 30 = r by omega, Nat.add_sub_cancel_left, show 1024 + n - 512 = 512 + n by omega]
theorem inv_ok {n u} (h : n < 1920) (l : u < 8) : Ok ((ar (n / 64), 64 * u + (512 + n % 64)), .inv (n / 64) (n % 64) u) := by
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (all_ok (invs (n / 64) (by omega)) n (by omega) (by omega))
  refine ok_of (highL_ok x l) ?_ (List.forall_mem_map.2 fun v m => LoB.ln y v (List.mem_range.1 m) _ (.head _))
  rw [rule, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, aix_ar,
    (dm (by omega)).1, (dm (by omega)).2, show (8 * (n / 64) + 1) / 8 = n / 64 by omega, show (64 * u + (512 + n % 64)) % 64 = n % 64 by omega,
    show (64 * u + (512 + n % 64) - 512) / 64 = u by omega]
theorem rng2_all {α} {n m} {f : Nat → Nat → α} {P : α → Prop} (h : ∀ i < n, ∀ j < m, P (f i j)) : ∀ z ∈ rng2 n m f, P z := fun z t => by
  simp only [rng2, List.mem_flatMap, List.mem_map, List.mem_range] at t
  obtain ⟨i, a, j, b, rfl⟩ := t; exact h i a j b
theorem lin_ok : ∀ l ∈ linB (), Ok (step l) := fun l m => by
  simp only [linB, fbits, aesB, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons] at m
  rcases m with ⟨f, a, i, b, rfl⟩ | ⟨y, ⟨i, a, ⟨r, b, c⟩ | ⟨j, b, rfl | ⟨r, c, rfl⟩⟩⟩, u, d, rfl⟩ | ⟨d, a, rfl⟩
  exacts [fact_ok a b, key_ok b a d y c, first_ok b a d, round_ok b a d c, place_ok a]
/-- The part of the test full that reads no file holds. -/
theorem _root_.ByteValidator.tri_steps : tri (fsteps (linB ())) = true := tri_of ht_lt fun z m => by
  have h : ∀ L, (∀ l ∈ L, Ok (step l)) → ∀ z ∈ fsteps L, Ok z := fun L h => List.forall_mem_append.2 ⟨List.forall_mem_map.2 h, List.forall_mem_append.2
    ⟨rng2_all fun _ a _ b => outA_ok a b, List.forall_mem_append.2 ⟨rng2_all fun _ a _ b => outB_ok a b, List.forall_mem_append.2
      ⟨rng2_all fun _ a _ b => and_ok a b, rng2_all fun _ a _ b => inv_ok a b⟩⟩⟩⟩
  exact h _ lin_ok z m
#print axioms tri_steps
end ByteValidator.Order
