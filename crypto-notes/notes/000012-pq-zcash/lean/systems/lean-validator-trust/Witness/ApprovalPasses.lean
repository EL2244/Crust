import Witness.ApprovalFacts
import Validator.StepBounds
import Authority.ApprovalTables.Validator
/-! The validator's own approval table passes its test, for every matrix. -/
namespace ByteValidator.ApprovalTable.Closed
open Hint
attribute [local irreducible] z unpack xor dbl twice Hint.A Hint.D addF tab
/-! The facts, by index. -/
theorem keyG_ok {k i} (a : k < 2) (b : i < 240) : keyG k i = true := by
  interval_cases k; exacts [all_ok keyG0 i (by omega) (by omega), all_ok keyG1 i (by omega) (by omega)]
theorem keyT_ok {k n} (a : k < 2) (b : n < 208) : keyT k n = true := by
  interval_cases k; exacts [all_ok keyT0 n (by omega) (by omega), all_ok keyT1 n (by omega) (by omega)]
theorem early_ok {q r i} (a : q < 10) (b : r < 2) (c : i < 16) : z.S q r i = z.H (z.A (104 + 32 * q + 16 * r + i)) := by
  have h : early (32 * q + 16 * r + i) = true := by
    by_cases e : q < 5
    exacts [all_ok early0 _ (by omega) (by omega), all_ok early1 _ (by omega) (by omega)]
  have := same_eq h
  rwa [show (32 * q + 16 * r + i) / 32 = q by omega, show (32 * q + 16 * r + i) % 32 / 16 = r by omega,
    show (32 * q + 16 * r + i) % 16 = i by omega, ← Nat.add_assoc, ← Nat.add_assoc] at this
theorem order_ok {t} (h : t < 424) : z.A t ≤ z.N t ∧ z.A t ≤ 192 ∧ z.N t ≤ 193 := by
  have := all_ok order0 t (by omega) (by omega)
  simpa only [order, Bool.and_eq_true, Nat.ble_eq, and_assoc] using this
theorem gate_ok {u} (h : u < 2112) : digest (z.F u) = z.D u ∧ 1 ≤ z.L u ∧ ∀ t ∈ z.F u, t.1 ≤ 2176 ∧ z.L t.1 < z.L u := by
  have := all_ok (gates (u / 192) (by omega)) u (by omega) (by omega)
  simpa only [gate, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] using this
theorem last_ok {q p} (a : q < 10) (b : p < 16) : ∀ t ∈ z.S q 14 p, t.1 ≤ 2176 := by
  have := all_ok last0 (16 * q + p) (by omega) (by omega)
  rw [last, show (16 * q + p) / 16 = q by omega, show (16 * q + p) % 16 = p by omega] at this
  simpa only [List.all_eq_true, Nat.ble_eq] using this
theorem F_inj {u v} (a : u < 2112) (b : v < 2112) (e : z.F u = z.F v) : u = v :=
  Kernel.sep_ok 32 apart (p := (z.D u, u)) (q := (z.D v, v)) (List.mem_map.2 ⟨u, List.mem_range.2 a, rfl⟩) (List.mem_map.2 ⟨v, List.mem_range.2 b, rfl⟩)
    ((gate_ok a).1.symm.trans (e ▸ (gate_ok b).1))
theorem slot_lt {j} (h : j ≤ 192) : slot j < 2112 := by unfold slot; split <;> omega
theorem F_slot {j} (h : j ≤ 192) : z.F (slot j) = z.H j := by
  unfold slot; split
  · subst j; exact if_pos rfl
  · rw [Hint.F, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
theorem H_inj {i j} (a : i ≤ 192) (b : j ≤ 192) (e : z.H i = z.H j) : i = j := by
  have := F_inj (slot_lt a) (slot_lt b) (by rw [F_slot a, F_slot b, e])
  unfold slot at this; split at this <;> split at this <;> omega
theorem F_gate {q r i} (a : q < 10) (b : r < 12) (c : i < 16) (d : 192 * q + 16 * r + i ≠ 571) : z.F (192 * q + 16 * r + i) = z.S q (r + 2) i := by
  rw [Hint.F, if_neg d, if_pos (by omega), show (192 * q + 16 * r + i) / 192 = q by omega, show (192 * q + 16 * r + i) % 192 / 16 = r by omega,
    show (192 * q + 16 * r + i) % 16 = i by omega]
theorem X_ok {k i} (a : k < 2) (b : i < 240) (c : 32 ≤ i) (d : i % 16 < 4) : z.X k i = z.H (z.A (use k i)) := by
  have := keyG_ok a b
  rw [keyG, if_neg (by omega)] at this
  have := (Bool.and_eq_true_iff.1 this).1
  rw [if_pos d] at this; exact same_eq this
theorem W_low {k i} (a : k < 2) (b : i < 32) : z.W k i = [(2112 + 32 * k + i, 1)] := by
  have := keyG_ok a (show i < 240 by omega)
  rw [keyG, if_pos b] at this; exact same_eq this

/-! The generator. -/
/-- From a state in P, m returns a and ends in Q. -/
def Tri {α} (P : Array Fm × Std.HashMap Fm Nat → Prop) (m : M α) (a : α) (Q : Array Fm × Std.HashMap Fm Nat → Prop) : Prop := ∀ s, P s → (m s).1 = a ∧ Q (m s).2
namespace Tri
variable {α β : Type} {P Q R : Array Fm × Std.HashMap Fm Nat → Prop}
theorem pure {a b : α} (e : a = b) (h : P = Q) : Tri P (pure a) b Q := fun _ p => ⟨e, h ▸ p⟩
theorem bind {m : M α} {f : α → M β} {a b} (x : Tri P m a Q) (y : Tri Q (f a) b R) : Tri P (m >>= f) b R := fun s p => by
  have ⟨u, v⟩ := x s p
  have := y _ v
  rw [← u] at this; exact this
theorem fold {I : Nat → _ → Prop} {f : β → Nat → M β} {b : Nat → β} : ∀ n s, (∀ i, s ≤ i → i < s + n → Tri (I i) (f (b i) i) (b (i + 1)) (I (i + 1))) →
    Tri (I s) ((List.range' s n).foldlM f (b s)) (b (s + n)) (I (s + n))
  | 0, _, _ => pure rfl rfl
  | n + 1, s, h => by
    rw [List.range'_succ, List.foldlM_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact (h s (by omega) (by omega)).bind (fold n (s + 1) fun i a b => h i (by omega) (by omega))
theorem map {I : Nat → _ → Prop} {f : Nat → M β} {b : Nat → β} : ∀ n s, (∀ i, s ≤ i → i < s + n → Tri (I i) (f i) (b i) (I (i + 1))) →
    Tri (I s) ((List.range' s n).mapM f) ((List.range' s n).map b) (I (s + n))
  | 0, _, _ => pure rfl rfl
  | n + 1, s, h => by
    rw [List.range'_succ, List.mapM_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact (h s (by omega) (by omega)).bind ((map n (s + 1) fun i a b => h i (by omega) (by omega)).bind (pure rfl rfl))
end Tri
/-- The gates below c and the first n shared boxes are filled in. -/
structure Filled (n c : Nat) (s : Array Fm × Std.HashMap Fm Nat) : Prop where
  sz : s.1.size = 2112
  low : ∀ u < c, u ≠ 571 → s.1[u]! = z.F u
  sh : ∀ j < n, s.1[slot j]! = z.F (slot j)
  ct : s.2.size = n
  yes : ∀ j < n, s.2[z.H j]? = some (1920 + j)
  no : ∀ x, (∀ j < n, z.H j ≠ x) → s.2[x]? = none
theorem set_get {a : Array Fm} {v u x} (h : v < a.size) : (a.set! v x)[u]! = if u = v then x else a[u]! := by
  by_cases e : u = v
  · subst e; simp [h]
  · rw [if_neg e]; simp [getElem!_def, Array.getElem?_setIfInBounds_ne (Ne.symm e)]
theorem set_keep {a : Array Fm} {v u} (h : v < a.size) (e : a[u]! = z.F u ∨ u = v) : (a.set! v (z.F v))[u]! = z.F u := by
  rw [set_get h]; split
  · subst u; rfl
  · exact e.resolve_right ‹_›
theorem box_shared {t c x} (l : t < 424) (e : x = z.H (z.A t)) : Tri (Filled (z.N t) c) (box x none) (out (slot (z.A t))) (Filled (z.N (t + 1)) c) := by
  obtain ⟨j1, j2, j3⟩ := order_ok l
  rw [show z.N (t + 1) = max (z.N t) (z.A t + 1) from rfl]
  generalize z.A t = j at *; generalize z.N t = n at *
  rintro ⟨a, h⟩ I; subst x
  have u : h.getD (z.H j) (1920 + h.size) = 1920 + j := by
    rw [Std.HashMap.getD_eq_getD_getElem?]
    by_cases g : j < n
    · rw [I.yes j g]; rfl
    · rw [I.no _ fun i m e => by have := H_inj (by omega) j2 e; omega, I.ct]; show 1920 + n = _; omega
  have v : (if 1920 + j = 2112 then 571 else 1920 + j) = slot j := by unfold slot; split <;> split <;> omega
  have r : box (z.H j) none (a, h) = (out (slot j), a.set! (slot j) (z.F (slot j)), h.insert (z.H j) (1920 + j)) := by
    simp only [box, reduceCtorEq, if_false, if_true, Option.getD_none, u, v, F_slot j2, out]
  rw [r]
  have s : slot j < a.size := (slot_lt j2).trans_eq I.sz.symm
  refine ⟨rfl, by simpa using I.sz, fun u x y => set_keep s (.inl (I.low u x y)), fun i m => set_keep s ?_, ?_, fun i m => ?_, fun x m => ?_⟩
  · by_cases g : i < n
    exacts [.inl (I.sh i g), .inr (congrArg _ (by omega))]
  · have := I.ct
    rw [Std.HashMap.size_insert]; simp only [Std.HashMap.mem_iff_isSome_getElem?]
    by_cases g : j < n
    · have y : h[z.H j]? = _ := I.yes j g
      simp only [y, Option.isSome_some, if_true] at *; omega
    · have y : h[z.H j]? = _ := I.no _ fun i m e => by have := H_inj (by omega) j2 e; omega
      simp only [y, Option.isSome_none, Bool.false_eq_true, if_false] at *; omega
  · rw [Std.HashMap.getElem?_insert]; split
    · rw [H_inj j2 (show i ≤ 192 by omega) (eq_of_beq ‹_›)]
    · exact I.yes i (by by_contra g; rename_i k; exact k (by rw [show i = j by omega]; exact beq_self_eq_true _))
  · rw [Std.HashMap.getElem?_insert, if_neg fun g => m j (by omega) (eq_of_beq g)]
    exact I.no x fun i g => m i (by omega)
theorem box_own {n g x} (l : g < 1920) (e : g ≠ 571 → x = z.F g) : Tri (Filled n g) (box x (some g)) (if g = 571 then [] else out g) (Filled n (g + 1)) := by
  rintro ⟨a, h⟩ I
  by_cases k : g = 571
  · subst k; exact ⟨rfl, I.sz, fun u x y => I.low u (by omega) y, I.sh, I.ct, I.yes, I.no⟩
  have r : box x (some g) (a, h) = (out g, a.set! g (z.F g), h) := by
    simp only [box, Option.some.injEq, k, reduceCtorEq, if_false, Option.getD_some, show g ≠ 2112 by omega, e k, out]
  rw [r, if_neg k]
  have s : g < a.size := by have := I.sz; dsimp only at this; omega
  refine ⟨rfl, by simpa using I.sz, fun u x y => set_keep s ?_, fun i m => set_keep s (.inl (I.sh i m)), I.ct, I.yes, I.no⟩
  by_cases g : u = g
  exacts [.inr g, .inl (I.low u (by omega) y)]
theorem tab_push {α} (n) (f : Nat → α) : (tab n f).push (f n) = tab (n + 1) f := by unfold tab; exact (Array.ofFn_succ (n := n) (f := fun i => f i)).symm
theorem tab_zero {α} (f : Nat → α) : tab 0 f = #[] := by unfold tab; rfl
theorem tab_same {α n} {f g : ℕ → α} (h : ∀ i < n, f i = g i) : tab n f = tab n g := by unfold tab; exact congrArg _ (funext fun i => h i i.2)
theorem keys_ok {k} (a : k < 2) : Tri (Filled (z.N (52 * k)) 0) (keys k) (tab 240 (z.W k)) (Filled (z.N (52 * (k + 1))) 0) := by
  have := Tri.fold (I := fun i => Filled (z.N (use k i)) 0) (b := fun i => tab i (z.W k)) (f := fun w i => if i < 32 then pure (w.push [(2112 + 32 * k + i, 1)]) else do
    let t := w[if i % 32 < 4 then i - i % 4 - 4 + (i + 1) % 4 else i - 4]!
    let t ← if i % 16 < 4 then box t none else pure t
    pure (w.push (xor (if i % 32 = 0 then xor t [(2176, .ofNat _ (2 ^ (i / 32 - 1)))] else t) w[i - 32]!))) 240 0 fun i _ b => by
      split
      · exact .pure (by rw [← W_low a ‹_›, tab_push]) (by rw [show use k i = use k (i + 1) by unfold use; omega])
      have g := keyG_ok a (show i < 240 by omega)
      rw [keyG, if_neg ‹_›] at g
      have g := same_eq (Bool.and_eq_true_iff.1 g).2
      have x : (tab i (z.W k))[if i % 32 < 4 then i - i % 4 - 4 + (i + 1) % 4 else i - 4]! = z.X k i := tab_get _ (by split <;> omega)
      dsimp only
      rw [x, tab_get _ (show i - 32 < i by omega)]
      split
      · rw [if_pos ‹i % 16 < 4›] at g
        refine (box_shared (by unfold use; omega) (X_ok a (by omega) (by omega) ‹_›)).bind (.pure ?_ ?_)
        · rw [← g, tab_push]
        · rw [show use k i + 1 = use k (i + 1) by unfold use; omega]
      · rw [if_neg ‹¬ i % 16 < 4›] at g
        refine Tri.bind (.pure rfl rfl) (.pure ?_ ?_)
        · rw [← g, tab_push]
        · rw [show use k i = use k (i + 1) by unfold use; omega]
  rw [tab_zero, show use k 0 = 52 * k from rfl, show use k (0 + 240) = 52 * (k + 1) by unfold use; omega, ← List.range_eq_range'] at this
  exact this
theorem map_get {α} [Inhabited α] {n i} (f : Nat → α) (h : i < n) : ((List.range n).map f)[i]! = f i := by simp [h]
theorem enc_ok {q} (a : q < 10) : Tri (Filled (z.N (104 + 32 * q)) (192 * q)) (enc (tab 240 (z.W (kq q))) q (jq q)) (tab 16 (z.S q 14))
    (Filled (z.N (104 + 32 * (q + 1))) (192 * (q + 1))) := by
  have := Tri.fold (I := fun r => Filled (z.N (104 + 32 * q + 16 * min (r - 1) 2)) (192 * q + 16 * (r - 3))) (b := fun r => tab 16 (z.S q (r - 1)))
    (f := fun s r => do
      let b ← (List.range 16).mapM fun i => box s[i]! (if r < 3 then none else some (192 * q + 16 * (r - 3) + i))
      pure (tab 16 fun i => let t := fun e => b[5 * (i - i % 4 + (i + e) % 4) % 16]!
        xor (tab 240 (z.W (kq q)))[16 * r + i]! (if r = 14 then t 0 else xor (dbl (xor (t 0) (t 1))) (xor (t 1) (xor (t 2) (t 3)))))) 14 1 fun r b c => by
      have m := Tri.map (I := fun i => Filled (z.N (104 + 32 * q + 16 * min (r - 1) 2 + if r < 3 then i else 0)) (192 * q + 16 * (r - 3) + if r < 3 then 0 else i))
        (f := fun i => box (tab 16 (z.S q (r - 1)))[i]! (if r < 3 then none else some (192 * q + 16 * (r - 3) + i))) (b := z.B q r) 16 0 fun i _ d => by
          rw [tab_get _ (show i < 16 by omega), Hint.B]
          by_cases e : r < 3
          · simp only [e, if_true, show min (r - 1) 2 = r - 1 by omega]
            exact box_shared (by omega) (early_ok a (by omega) (by omega))
          · simp only [e, if_false]
            exact box_own (by omega) fun k => by rw [F_gate a (by omega) (by omega) k, show r - 3 + 2 = r - 1 by omega]
      rw [← List.range_eq_range', ite_self, Nat.add_zero, Nat.add_zero] at m
      refine m.bind (.pure (tab_same fun i d => ?_) ?_)
      · simp only [map_get _ (Nat.mod_lt _ (show 0 < 16 by omega)), tab_get _ (show 16 * r + i < 240 by omega), Nat.add_sub_cancel]
        rw [Hint.S, if_neg (show r ≠ 0 by omega), twice_eq]
      · exact congrArg₂ Filled (congrArg _ (by split <;> omega)) (by split <;> omega)
  rw [show 104 + 32 * q + 16 * min (1 + 14 - 1) 2 = 104 + 32 * (q + 1) by omega, show 192 * q + 16 * (1 + 14 - 3) = 192 * (q + 1) by omega,
    show tab 16 (z.S q (1 - 1)) = tab 16 fun i => if i % 4 = 0 ∧ (jq q).testBit (i / 4) then xor (tab 240 (z.W (kq q)))[i]! [(2176, 1)] else (tab 240 (z.W (kq q)))[i]! from
      tab_same fun i d => by rw [tab_get _ (show i < 240 by omega), Hint.S, if_pos rfl]] at this
  exact this
theorem run_ok : Tri (Filled 0 0) (do let z ← keys 0; let k ← keys 1; (List.range 10).mapM fun q => if q < 3 then enc z q q else enc k q (q - 3))
    ((List.range 10).map fun q => tab 16 (z.S q 14)) (Filled 193 1920) := by
  have m := Tri.map (I := fun q => Filled (z.N (104 + 32 * q)) (192 * q)) (b := fun q => tab 16 (z.S q 14))
    (f := fun q => if q < 3 then enc (tab 240 (z.W 0)) q q else enc (tab 240 (z.W 1)) q (q - 3)) 10 0 fun q _ d => by
      have := enc_ok (show q < 10 by omega)
      unfold kq jq at this
      split <;> simpa only [*, if_true, if_false] using this
  rw [← List.range_eq_range', show z.N (104 + 32 * (0 + 10)) = 193 from used] at m
  exact (keys_ok (by omega : 0 < 2)).bind ((keys_ok (by omega : 1 < 2)).bind m)
/-- The block of group i. -/
def grp (i : Nat) : Nat := if i % 4 = 0 then 3 + i / 4 else i % 4 - 1
theorem forms_ok : forms.size = 2560 ∧ (∀ u < 2112, forms[u]! = z.F u) ∧
    ∀ n < 448, forms[2112 + n]! = if n % 64 = 63 then [] else z.S (grp (n / 16)) 14 (n % 16) := by
  have ⟨x, y⟩ := run_ok (.replicate 2112 [], ∅) ⟨by simp, nofun, nofun, by simp, nofun, by simp⟩
  unfold forms
  generalize (do let z ← keys 0; let k ← keys 1; (List.range 10).mapM fun q => if q < 3 then enc z q q else enc k q (q - 3) : M _) (.replicate 2112 [], ∅) = r at *
  obtain ⟨s, a, h⟩ := r
  dsimp only at x ⊢; subst x
  have sz : a.size = 2112 := y.sz
  refine ⟨by rw [Array.size_append, tab_size, sz], fun u l => ?_, fun n l => ?_⟩
  · rw [get_append, if_pos (by omega)]
    by_cases e : u = 571
    · subst e; exact y.sh 192 (by omega)
    by_cases g : u < 1920
    · exact y.low u g e
    · have := y.sh (u - 1920) (by omega)
      rwa [show slot (u - 1920) = u by unfold slot; split <;> omega] at this
  · rw [get_append, if_neg (by omega), sz, Nat.add_sub_cancel_left, tab_get _ l]
    split; rfl
    rw [map_get _ (by split <;> omega), tab_get _ (Nat.mod_lt _ (by omega))]; rfl

/-! The test. -/
theorem toN_inj : ∀ {a b : Fm}, a.toN = b.toN → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    obtain ⟨u, v⟩ := List.cons.inj h; obtain ⟨s, t⟩ := Prod.mk.inj u
    rw [toN_inj v, Prod.ext s (Fin.ext t)]
/-- Where f is injective, the table finds each index. -/
theorem index {α} [BEq α] [Hashable α] [LawfulBEq α] (f : Nat → α) : ∀ n, (∀ u < n, ∀ v < n, f u = f v → u = v) → ∀ u < n,
    ((List.range n).foldl (fun (h : Std.HashMap α Nat) u => h.insert (f u) u) ∅).getD (f u) 0 = u
  | n + 1, i, u, l => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Std.HashMap.getD_insert]
    split
    · exact i _ (by omega) _ l (eq_of_beq ‹_›)
    · rename_i k
      exact index f n (fun u a v b => i u (by omega) v (by omega)) u (by by_contra g; exact k (by rw [show u = n by omega]; exact beq_self_eq_true _))
section
variable {T : ApTab} {ix : List (Nat × Nat) → Nat} (sb : ∀ u < 2112, (T.sym ix).sub (some (z.F u)) = some (out u))
theorem sym_xor (a b : Fm) : (T.sym ix).xor (some a) (some b) = some (xor a b) := by unfold xor; rfl
theorem sym_xt (a : Fm) : (T.sym ix).xt (some a) = some (dbl a) := by unfold dbl; rfl
theorem sym_cst (c) : (T.sym ix).cst c = some (rcon c) := rfl
theorem nth_map {α} (o : Ops α) {n i} (f : Nat → α) (h : i < n) : o.nth ((List.range n).map f) i = f i := by simp [Ops.nth, h]
/-- Round key r under key k. -/
def rk (k r : Nat) : List (Option Fm) := (List.range 16).map fun i => some (z.W k (16 * r + i))
theorem sym_col {k r t w} (l : w < 4) : ∀ c < 4, (T.sym ix).kcol (rk k r) (some t) w c = some (col k r t w c)
  | 0, _ => by rw [Ops.kcol, rk, nth_map _ _ (by omega), sym_xor]; rfl
  | c + 1, h => by rw [Ops.kcol, sym_col l c (by omega), rk, nth_map _ _ (by omega), sym_xor]; rfl
theorem key_eq {k} (a : k < 2) : ApTab.key (2112 + 32 * k) = rk k 0 ++ rk k 1 := by
  rw [ApTab.key, show List.range 32 = List.range 16 ++ (List.range 16).map (16 + ·) from rfl, List.map_append, List.map_map, rk, rk]
  congr 1 <;> refine List.map_congr_left fun i m => ?_ <;> have := List.mem_range.1 m <;> rw [W_low a (by omega)]
  · rw [Nat.mul_zero, Nat.zero_add]
  · rfl
include sb
theorem sym_keys {k} (a : k < 2) : ∀ r < 14, (T.sym ix).keys (ApTab.key (2112 + 32 * k)) r = (rk k r, rk k (r + 1))
  | 0, _ => by rw [Ops.keys, key_eq a, List.take_left' (by simp [rk]), List.drop_left' (by simp [rk])]
  | r + 1, h => by
    rw [Ops.keys, sym_keys a r (by omega)]
    refine congrArg (Prod.mk _) (List.map_congr_left fun i m => ?_)
    have m := List.mem_range.1 m
    have t := same_eq (keyT_ok a (show 16 * r + i < 208 by omega))
    have x := X_ok a (show 16 * (r + 2) + i % 4 < 240 by omega) (by omega) (by omega)
    have o := (order_ok (show 52 * k + 4 * r + i % 4 < 424 by omega)).2.1
    rw [show (16 * r + i) / 16 = r by omega, show (16 * r + i) % 16 = i by omega] at t
    rw [show use k (16 * (r + 2) + i % 4) = 52 * k + 4 * r + i % 4 by unfold use; omega, ← F_slot o, Hint.X,
      show (if (16 * (r + 2) + i % 4) % 32 < 4 then 16 * (r + 2) + i % 4 - (16 * (r + 2) + i % 4) % 4 - 4 + (16 * (r + 2) + i % 4 + 1) % 4 else 16 * (r + 2) + i % 4 - 4) =
        16 * (r + 1) + (12 + (i % 4 + 1 - r % 2) % 4) by
        rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> split <;> omega] at x
    dsimp only
    rw [rk.eq_1 k (r + 1), nth_map _ _ (by omega), x, sb _ (slot_lt o), sym_cst, sym_xor, sym_col (by omega) _ (by omega), ← t]
theorem sym_key {k} (a : k < 2) : ∀ r < 15, ((T.sym ix).keys (ApTab.key (2112 + 32 * k)) r).1 = rk k r
  | 0, _ => by rw [sym_keys sb a 0 (by omega)]
  | r + 1, h => by rw [Ops.keys, sym_keys sb a r (by omega)]
theorem sym_box {q r i} (a : q < 10) (b : r < 14) (c : i < 16) (d : 192 * q + 16 * (r - 2) + i ≠ 571) :
    (T.sym ix).sub (some (z.S q r i)) = some (z.B q (r + 1) i) := by
  unfold Hint.B; split
  · have o := (order_ok (show 104 + 32 * q + 16 * r + i < 424 by omega)).2.1
    rw [early_ok a (by omega) c, ← F_slot o, sb _ (slot_lt o), Nat.add_sub_cancel]
  · rw [show r + 1 - 3 = r - 2 by omega, if_neg d, ← sb _ (by omega), F_gate a (by omega) c d, show r - 2 + 2 = r by omega]
theorem kq_lt (q) : kq q < 2 := by unfold kq; split <;> omega
theorem sym_ast {q} (a : q < 10) : ∀ r < 14, (T.sym ix).ast (ApTab.key (2112 + 32 * kq q)) (blk (jq q)) r = (List.range 16).map fun i => some (z.S q r i)
  | 0, _ => List.map_congr_left fun i m => by
    have m := List.mem_range.1 m
    rw [ApTab.key, nth_map _ _ (by omega), sym_cst, sym_xor, ← W_low (kq_lt sb q) (by omega), blk, b16, map_get _ m, Hint.S, if_pos rfl]
    split
    · rfl
    · generalize z.W (kq q) i = w
      show some (xor w []) = _
      unfold xor; cases w <;> simp [addF]
  | r + 1, h => by
    rw [Ops.ast, sym_ast a r (by omega), sym_key sb (kq_lt sb q) _ (by omega)]
    refine List.map_congr_left fun i m => ?_
    have m := List.mem_range.1 m
    have g : ∀ d, (T.sym ix).nth ((List.range 16).map fun i => (T.sym ix).sub ((T.sym ix).nth ((List.range 16).map fun i => some (z.S q r i)) ((i + 4 * (i % 4)) % 16)))
        (i / 4 * 4 + (i + d) % 4) = some (z.B q (r + 1) (5 * (i - i % 4 + (i + d) % 4) % 16)) := fun d => by
      rw [nth_map _ _ (by omega), nth_map _ _ (by omega), sym_box sb a (by omega) (by omega) (by omega)]
      congr 2; omega
    dsimp only
    rw [if_neg (by omega), g, g, g, g, rk, nth_map _ _ m, sym_xor, sym_xor, sym_xor, sym_xt, sym_xor, sym_xor, Hint.S, twice_eq, if_neg (by omega)]
    dsimp only; rw [if_neg (by omega)]
theorem sym_end {q p} (a : q < 10) (b : p < 16) (c : ¬ (q = 2 ∧ p = 15)) :
    (T.sym ix).nth ((T.sym ix).ast (ApTab.key (2112 + 32 * kq q)) (blk (jq q)) (13 + 1)) p = some (z.S q 14 p) := by
  rw [Ops.ast, sym_ast sb a 13 (by omega), sym_key sb (kq_lt sb q) _ (by omega)]
  dsimp only
  rw [nth_map _ _ b, if_pos rfl, nth_map _ _ b, nth_map _ _ (by omega), sym_box sb a (by omega) (by omega) (by omega), rk, nth_map _ _ b, sym_xor, Hint.S,
    if_neg (by omega)]
  dsimp only; rw [if_pos rfl, show 5 * (p - p % 4 + (p + 0) % 4) % 16 = (p + 4 * (p % 4)) % 16 from by clear c; revert p; decide]
end
theorem L_le (u) : z.L u ≤ 16 := by
  unfold Hint.L; generalize z.l >>> 768 = a; generalize z.l >>> _ = b
  repeat' split
  all_goals omega
section
variable {T : ApTab} (fm : ∀ u < 2560, T.forms[u]! = (forms[u]!).toN)
include fm
theorem low {u} (h : u < 2112) : T.forms[u]! = (z.F u).toN := by rw [fm _ (by omega), forms_ok.2.1 u h]
theorem known_ok : ∀ n u, u < 2177 → z.L u ≤ n → (T.known n)[u]! = true
  | 0, u, a, b => by
    rw [ApTab.known, tab_get _ a, decide_eq_true_eq]
    by_contra g; have := (gate_ok (show u < 2112 by omega)).2.1; omega
  | n + 1, u, a, b => by
    rw [ApTab.known, tab_get _ a, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine (Nat.lt_or_ge u 2112).symm.imp_right fun l t m => ?_
    rw [low fm l, Fm.toN] at m
    obtain ⟨s, k, rfl⟩ := List.mem_map.1 m
    have := (gate_ok l).2.2 s k
    exact known_ok n s.1 (by omega) (by omega)
theorem known_all : (T.known 16).all id = true := by
  have : ∀ n, (∀ u < 2177, z.L u ≤ n + 1) → (T.known (n + 1)).all id = true := fun n h => Array.all_eq_true.2 fun u l => by
    have l' : u < 2177 := by rwa [ApTab.known, tab_size] at l
    rw [id_eq, ← getElem!_pos _ u l]; exact known_ok fm _ u l' (h u l')
  exact this 15 fun u _ => L_le u
theorem range_ok (sz : T.forms.size = 2560) : T.forms.all (·.all fun t => t.1 ≤ 2176 && t.2 < 256) = true :=
  Array.all_eq_true.2 fun u l => List.all_eq_true.2 fun t m => by
    have l' : u < 2560 := sz ▸ l
    rw [← getElem!_pos _ u l, fm _ l', Fm.toN] at m
    obtain ⟨s, k, rfl⟩ := List.mem_map.1 m
    clear m
    have : s.1 ≤ 2176 := by
      by_cases g : u < 2112
      · rw [forms_ok.2.1 u g] at k; exact ((gate_ok g).2.2 s k).1
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
        rw [forms_ok.2.2 n (by omega)] at k
        split at k; cases k
        exact last_ok (q := grp (n / 16)) (by unfold grp; split <;> omega) (Nat.mod_lt _ (by omega)) s k
    simp [this]
theorem sub_ok {ix} (h : ∀ u < 2112, ix T.forms[u]! = u) : ∀ u < 2112, (T.sym ix).sub (some (z.F u)) = some (out u) := fun u l => by
  have := h u l
  rw [low fm l] at this
  simp only [ApTab.sym, Option.bind_some, this, l, low fm l, and_self, if_true, out]
theorem group_ok {ix} (sb : ∀ u < 2112, (T.sym ix).sub (some (z.F u)) = some (out u)) {i p} (m : i < 28) (l : p < 16) {a b r} (ea : a = 2112 + 32 * 1) (eb : b = 2112 + 32 * 0)
    (er : r = 13 + 1) : some T.forms[2112 + 16 * i + p]! = if i % 4 = 3 ∧ p = 15 then some [] else ((T.sym ix).nth
      (if i % 4 = 0 then (T.sym ix).ast (ApTab.key a) (blk (i / 4)) r else (T.sym ix).ast (ApTab.key b) (blk (i % 4 - 1)) r) p).map Fm.toN := by
  subst ea eb er
  rw [Nat.add_assoc, fm _ (by omega), forms_ok.2.2 _ (by omega), show (16 * i + p) / 16 = i by omega, show (16 * i + p) % 16 = p by omega]
  by_cases e : i % 4 = 3 ∧ p = 15
  · rw [if_pos e, if_pos (by omega)]; rfl
  have := sym_end sb (q := grp i) (by unfold grp; split <;> omega) l (by unfold grp; split <;> omega)
  rw [if_neg e, if_neg (by omega), ← Option.map_some, ← this]
  by_cases g : i % 4 = 0
  · rw [if_pos g, grp, if_pos g, kq, jq, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg g, grp, if_neg g, kq, jq, if_pos (by omega), if_pos (by omega)]
theorem groups_ok {ix} (h : ∀ u < 2112, ix T.forms[u]! = u) (cl : T.cl = tab 28 (· / 4)) (mu : T.mu = tab 28 fun i => if i % 4 = 0 then NOL else i % 4 - 1 + i / 4) :
    T.groups ix = true := List.all_eq_true.2 fun i m => by
  have m := List.mem_range.1 m
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 ?_, beq_iff_eq.2 ?_⟩, List.all_eq_true.2 fun p l => beq_iff_eq.2 ?_⟩
  · rw [cl, tab_get _ m]
  · rw [mu, tab_get _ m]
  · exact group_ok fm (sub_ok fm h) m (List.mem_range.1 l) rfl rfl rfl
theorem test_of (a : T.n = 2112 ∧ T.nw = 2176) (sz : T.forms.size = 2560) (cl : T.cl = tab 28 (· / 4))
    (mu : T.mu = tab 28 fun i => if i % 4 = 0 then NOL else i % 4 - 1 + i / 4) : T.test T.hm = true :=
  have ix := index (fun u => T.forms[u]!) 2112 fun u a v b e => F_inj a b (toN_inj (by rwa [low fm a, low fm b] at e))
  have y := @Bool.and_eq_true_iff
  y.2 ⟨y.2 ⟨y.2 ⟨y.2 ⟨y.2 ⟨y.2 ⟨beq_iff_eq.2 a.1, beq_iff_eq.2 a.2⟩, beq_iff_eq.2 (by rw [cl, tab_size])⟩, beq_iff_eq.2 rfl⟩, range_ok fm sz⟩,
    groups_ok fm ix cl mu⟩, known_all fm⟩
end
theorem map_toN {a : Array Fm} {u} (h : u < a.size) : (a.map Fm.toN)[u]! = (a[u]!).toN := by simp [h]
/-- The table that the validator asks for passes the test. -/
theorem _root_.ByteValidator.ApTab.can_test (hm : Str) : (ApTab.can hm).test hm = true :=
  test_of (T := .can hm) (fun _ h => map_toN (h.trans_eq forms_ok.1.symm)) ⟨rfl, rfl⟩ (Array.size_map.trans forms_ok.1) rfl rfl
/-- So 16 passes give the final value of every wire. -/
theorem _root_.ByteValidator.ApTab.can_passes (hm : Str) (v n) : (ApTab.can hm).run v (16 + n) = (ApTab.can hm).run v 16 :=
  StepBounds.wires_count (ApTab.can_test hm) v n
/-- And the device is never the mute one. -/
theorem _root_.ByteValidator.devOf_eq (hm : Str) : devOf hm = (ApTab.can hm).dev := if_pos (ApTab.can_test hm)
#print axioms devOf_eq
#print axioms ApTab.can_test
#print axioms ApTab.can_passes
end ByteValidator.ApprovalTable.Closed
