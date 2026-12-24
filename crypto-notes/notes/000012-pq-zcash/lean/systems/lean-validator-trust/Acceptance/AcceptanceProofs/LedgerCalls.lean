import Acceptance.AcceptanceProofs.JoinWords
import Validator.ValidatorProofs.LedgerAccepts
import Acceptance.WalletRows.PaymentStatement
/-! The ledger's calls are asked; bytes are read back. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
variable {α β : Type} {n m : ℕ}
/-- With n calls, t gives a value in P, the value of f on all larger logs. -/
def Does (t : Q α) (n : ℕ) (f : Log → Option α) (P : α → Prop) : Prop := ∀ g ms, t.Goes Sa (fun v h _ => P v ∧ ∀ k, h.Le k → f k = some v) n g ms 0
section
variable {t : Q α} {f : Log → Option α} {P P' : α → Prop}
theorem Does.pure {v} (q : P v) : Does (.done v) n (fun _ => some v) P := fun _ _ => .here ⟨q, fun _ _ => rfl⟩
theorem Does.bind {u : α → Q β} {e : Log → α → Option β} {R} (x : Does t n f P) (y : ∀ v, P v → Does (u v) m (e · v) R) : Does (t.bind u) (n + m) (fun g => (f g).bind (e g)) R :=
  fun g ms => (x g ms).sure (fun _ => id) le_rfl fun v h ms _ _ q => (y v q.1 h ms).mono (fun _ => id) fun _ _ _ a _ d =>
    ⟨d.1, fun k l => (congrArg (·.bind (e k)) (q.2 k (a.1.trans l))).trans (d.2 k l)⟩
theorem Does.le (x : Does t n f P) (l : n ≤ m) (y : ∀ v, P v → P' v) : Does t m f P' := fun g ms => ((x g ms).mono (fun _ => id) fun v _ _ _ _ q => q.imp_left (y v)).le l le_rfl
theorem Does.map {e : α → β} {R} (x : Does t n f P) (y : ∀ v, P v → R (e v)) : Does (t.bind fun v => .done (e v)) n (fun g => (f g).map e) R := by
  simp only [Option.map_eq_bind]; exact x.bind (m := 0) fun v q => .pure (y v q)
end
theorem call {p} (s : Sa p) : Does (.ask p none .done) 1 (· p) fun _ => True := fun _ _ => .ask (n := 0) s fun a _ _ e => .here ⟨trivial, fun _ l => l p a e⟩
theorem fold {t : β → α → Q β} {f : Log → β → α → Option β} {I : ℕ → β → Prop} : ∀ (l : List α) {i b}, (∀ j a b, l[j]? = some a → I (i + j) b → Does (t b a) n (f · b a) (I (i + j + 1))) →
    I i b → Does (foldQ t l b) (n * l.length) (fun g => l.foldlM (f g) b) (I (i + l.length))
  | [], _, _, _, h => .pure h
  | a :: l, i, b, t, h => ((t 0 a b rfl h).bind fun v q => fold l (i := i + 1) (fun j x y e => by simpa only [Nat.add_right_comm i 1, ← Nat.add_assoc] using t (j + 1) x y e) q).le
      (by rw [List.length_cons, Nat.mul_succ]; omega) fun _ => by simp only [List.length_cons, Nat.add_right_comm i 1]; exact id
theorem go {a w} (ha : a = 1 ∨ a = 2) (hw : w ≤ 64) : ∀ j i f r c p d o, Does (goQ a w j i f r c p d o) (j + 1)
    (fun g => (gbGo g a j i f r c p d o).bind fun z => (g z.1).map fun y => ((y 0).1.take w, z.1 :: z.2)) (·.1.length = w) := by
  have s : ∀ f r i c p, Sa (gpt a f r i c p) := fun _ _ _ _ _ => ha.imp (by rintro rfl; rfl) (by rintro rfl; rfl)
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ => (call (s ..)).map fun y _ => by simp [(y 0).2, hw]
  | succ j ih =>
    intro i f r c p d o
    simp only [gbGo, Option.bind_assoc]
    exact ((call (s f r i c p)).bind fun y _ => ih (i + 1) 0 0 ((y 0).1.take 40) (d.take 80) (d.drop 80) (gpt a f r i c p :: o)).le (by omega) fun _ => id
theorem dg {a} (ha : a = 1 ∨ a = 2) (ro) {d : Str} {w} (hw : w ≤ 64) (l : d.length ≤ 80 * (n + 1)) : Does (digQ a ro d w) (n + 1) (ByteValidator.dig · a ro d w) (·.1.length = w) :=
  (go ha hw _ _ _ _ _ _ _ _).le (by omega) fun _ => id
theorem zc2 (r pl) {d : Str} (l : d.length ≤ 104) : Does (zcQ r pl d) 2 (zc · r pl d) (·.length = 40) := (dg (n := 1) (.inr rfl) _ (by decide) (by simp; omega)).map fun _ => id
theorem zid2 (l) {a b : Str} (ha : a.length = 40) (hb : b.length = 40) : Does (zidQ l a b) 2 (zid · l a b) (·.length = 32) := (zc2 _ _ (by simp [ha, hb])).map fun _ e => by simp [e]
def FL (F : FS) : Prop := F.nr.1.length = 32 ∧ F.fw.length = 40
theorem add {F : FS} (h : FL F) {r fw : Str} (N) (e : r.length = 136 + 64 * ntops r) (l : r.length ≤ 80 * (n + 1)) (w : fw.length = 40) :
    Does (F.addQ r fw N) (n + 2) (F.add · r fw N) fun G => FL G ∧ G.recs = F.recs ++ [r] ∧ G.N = N := by
  simp only [FS.add, if_neg (not_not.2 e)]
  refine Does.map (n := n + 1 + 1) (P := (·.1.length = 32)) (.bind (dg (.inl rfl) _ (by decide) l) fun y u => ?_) fun _ u => ⟨⟨u, w⟩, rfl, rfl⟩
  exact (dg (n := 0) (.inl rfl) _ (by decide) (by simp [u, h.1])).map fun _ => id
/-- The way up from y beside the pads. -/
def upL (t : ℕ) (pad : ℕ → Str) (y : Str) : ℕ → Str
  | 0 => y
  | n + 1 => H (two t (n + 1) (upL t pad y n) (pad n))
theorem ups_one (t pad y) : ∀ n, ups t pad [y] n = [upL t pad y n]
  | 0 => rfl
  | n + 1 => by rw [ups, ups_one t pad y n, up, upL]
attribute [local irreducible] H padT in
theorem rec_one (f) {k : List ℕ} (h : k.length ≤ 2) : (record f k).length = 200 ∧ ntops (record f k) = 1 ∧
    topAt (record f k) 0 = upL 25 (padT.getD · []) ((fls 1 (0 :: k)).headD []) 19 := by
  have e : ∀ x : Str, ((zf 128 x).take 128).length = 128 := fun x => by simp [zf]; omega
  rw [record, show k.length / 3 + 1 = 1 by omega, fls, fls, ups_one, List.headD_cons, upL]
  generalize List.foldl _ _ _ = x, two _ _ _ _ = y
  refine ⟨by simp only [List.length_append, e]; simp, ?_, ?_⟩
  · rw [ntops, List.append_assoc, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp), ExecLedger.val_le]; rfl
  · rw [topAt, List.drop_left' (by simp only [List.length_append, e]; simp)]; simp [List.take_of_length_le]
theorem close {F : FS} (h : FL F) (f) {k : List ℕ} (l : k.length ≤ 2) : Does (F.closeQ f k) 8 (F.close · f k) fun G => FL G ∧ G.recs = F.recs ++ [record f k] ∧ G.N = k.length := by
  have r := rec_one f l
  refine (zc2 _ _ (by simp [h.2])).bind (m := 6) fun w u => Does.bind (n := 2) (m := 4) (P := (·.length = 40)) ?_ fun w u => add h _ (by rw [r.1, r.2.1]) (by omega) u
  rcases k with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  exacts [.pure u, by simpa [zf2] using zc2 2 _ (by simp [u]), by simpa [zf2] using zc2 2 _ (by simp [u]), by simp at l]
theorem back_eq [Inhabited α] {a : Array α} {e} (s : a.size = e + 1) : a.back? = some a.back! ∧ a[e]? = some a.back! := by simp [Array.back?, Array.back!, s]
theorem push1 {a : Array FS} {u : FS → Q FS} {f : Log → FS → Option FS} {P : ℕ → FS → Prop} {e} (s : a.size = e + 1) (h : ∀ i F, a[i]? = some F → P i F)
    (t : ∀ F, P e F → Does (u F) n (f · F) (P (e + 1))) : Does (pushQ a u) n (fun g => push a (f g)) fun b => b.size = e + 2 ∧ ∀ i F, b[i]? = some F → P i F := by
  simp only [push, (back_eq s).1, Option.bind_some]
  refine (t _ (h e _ (back_eq s).2)).map fun G u => ⟨by simp [s], fun i F x => ?_⟩
  rw [Array.getElem?_push] at x
  split at x
  exacts [by cases x; rwa [‹i = _›, s], h i F x]
variable {c : Cfg}
def nx (c : Cfg) (g : Log) (s : LS) (an : Str × Str) (ms : List Mint) (fo : List Form) : Option Nx := let t := s.len
  (grow c g (s.born c ms fo) t s.fr an).bind fun r => (shut c g (fo.flatMap (·.filed c) :: s.cur) t s.files).bind fun fs => fs[min (c.ix (t + 1)) 1023]?.bind fun F => (zid g (t + 1) r.2.2 F.fw).map (⟨r, fs, F, ·⟩)
theorem rise_len : ∀ fr h t (z : Str), z.length = 64 → (rise h t z fr).1.length = 64
  | [], _, _, _, l => l
  | _ :: fr, _, _, _, _ => by rw [rise]; split <;> exact rise_len fr _ _ _ (H_len _)
theorem nx_does {s : LS} {ms} {fo : List Form} {P : ℕ → FS → Prop} (t : s.len < 2 ^ 25 ∧ c.era s.len < 1023) (fr : s.fr.length = 25) (a : s.anc.head!.2.length = 40)
    (b : (s.born c ms fo).length ≤ 2 ∧ ∀ y ∈ s.born c ms fo, y.length = 62) (f : (fo.flatMap (·.filed c) :: s.cur).reverse.flatten.length ≤ 2)
    (sz : s.files.size = c.era s.len + 1) (h : ∀ i F, s.files[i]? = some F → FL F ∧ P i F) (p : let e := c.era s.len; let k := ((fo.flatMap (·.filed c) :: s.cur).reverse.flatten.map val).mergeSort
      ∀ F G, P e F → G.recs = F.recs ++ [record e k] ∧ G.N = k.length → P (e + 1) G) : Does (nxQ c s ms fo) 14 (nx c · s s.anc.head! ms fo) fun x =>
      [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32] ∧ ∀ i F, x.fs[i]? = some F → FL F ∧ P i F := by
  refine Does.bind (n := 4) (m := 10) (P := fun r => r.2.1.length = 64 ∧ r.2.2.length = 40) ?_ fun r u => Does.bind (n := 8) (m := 2)
    (P := fun b => c.era (s.len + 1) < b.size ∧ ∀ i F, b[i]? = some F → FL F ∧ P i F) ?_ fun b v => ?_
  · simp only [grow, if_neg t.1.not_ge]
    refine ((fold (I := fun _ w => w.length = 40) (i := 0) _ (fun j z w e u => zc2 _ _ ?_) a).bind (m := 0) fun w u => .pure ⟨?_, u⟩).le (by simp; omega) fun _ => id
    · obtain ⟨y, m, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx (List.mem_of_getElem? e))
      simp [u, ← e, b.2 y m]
    · rcases e : s.fr with _ | _
      · simp [e] at fr
      · rw [rise]; split <;> exact rise_len _ _ _ _ (H_len _)
  · have e : c.era (s.len + 1) = c.era s.len + if c.E ∣ s.len + 1 then 1 else 0 := Nat.succ_div
    simp only [shut]
    split
    · exact (push1 sz h fun F u => (close u.1 _ (by rwa [List.length_mergeSort, List.length_map])).le le_rfl fun G v => ⟨v.1, p F G u.2 v.2⟩).le le_rfl fun b v => ⟨by split at e <;> omega, v.2⟩
    · exact .pure ⟨by rw [e, if_neg fun d => ‹¬ (_ ∧ _)› ⟨Nat.mod_eq_zero_of_dvd d, t.2⟩]; omega, h⟩
  · have l : min (c.ix (s.len + 1)) 1023 < b.size := ((min_le_left _ _).trans (ix_le le_rfl)).trans_lt v.1
    have w := (v.2 _ _ (Array.getElem?_eq_getElem l)).1
    simp only [Array.getElem?_eq_getElem l, Option.bind_some, getElem!_pos b (min (c.ix (s.len + 1)) 1023) l]
    exact (zid2 _ u.2 w.2).map fun z y => ⟨by simp [u, w.1, y], v.2⟩
/-! Bytes -/
theorem get_app {k} {s : List Str} (a r : Str) (e : s.getD k [] = a ++ r) (l : a.length = n) : get k n s = some (a, s.set k r) := by
  simp only [ByteValidator.get, e, List.take_left' l, List.drop_left' l, l, if_true]
theorem bind_eq {p : Rd α} {f : α → Rd β} {s a s'} (h : p s = some (a, s')) : (p >>= f) s = f a s' := by simp [bind, StateT.bind, h]
theorem num_app {k x} {s : List Str} (r : Str) (e : s.getD k [] = le n x ++ r) (l : x < 256 ^ n) : num k n s = some (x, s.set k r) := by
  simp [num, Functor.map, StateT.map, get_app _ r e (le_len _ _), ExecLedger.val_le, Nat.mod_eq_of_lt l]
theorem leb_app {k} (r : Str) : ∀ f {x} {s : List Str}, s.getD k [] = lebE (f + 1) x ++ r → x < 128 ^ (f + 1) → leb k (f + 1) s = some (x, s.set k r) := by
  intro f
  induction f with
  | zero => exact fun e l => by rw [lebE, if_pos (by omega)] at e; rw [leb, bind_eq (num_app r e (by omega)), if_pos (by omega)]; rfl
  | succ f ih =>
    intro x s e l
    rw [lebE] at e
    split at e
    · rw [leb, bind_eq (num_app r e (by omega)), if_pos ‹_›]; rfl
    · have : k < s.length := by by_contra h; simp [List.getD, List.getElem?_eq_none (not_lt.1 h), le] at e
      rw [leb, bind_eq (num_app _ (e.trans (List.append_assoc _ _ _)) (by omega)), if_neg (by omega), bind_eq (ih (x := x / 128) (by simp [this]) (by omega)), List.set_set]
      exact congrArg (fun y => some (y, s.set k r)) (by omega)
theorem leb_len : ∀ f j x, x < 128 ^ (j + 1) → (lebE f x).length ≤ j + 1
  | 0, _, _, _ => Nat.zero_le _
  | f + 1, j, x, l => by
    rw [lebE]; split
    · simp
    · rcases j with _ | j
      · omega
      · have := leb_len f j (x / 128) (by omega); simp; omega
theorem many_body : ∀ cs : List Str, (∀ x ∈ cs, x.length < 2 ^ 28) → many (leb 0 5 >>= get 0) cs.length [body cs] = some (cs, [[]])
  | [], _ => rfl
  | x :: cs, h => by
    have := h x (.head _)
    rw [List.length_cons, many, bind_eq ((bind_eq (leb_app (x ++ body cs) 4 (List.append_assoc _ _ _) (by omega))).trans (get_app x (body cs) rfl rfl))]
    exact bind_eq (many_body cs fun y m => h y (.tail _ m))
theorem body_len : ∀ cs : List Str, (∀ x ∈ cs, x.length < 2 ^ 28) → (body cs).length ≤ 4 * cs.length + (cs.map List.length).sum
  | [], _ => le_rfl
  | x :: cs, h => by
    have := leb_len 5 3 _ (h x (.head _)); have := body_len cs fun y m => h y (.tail _ m)
    simp only [body, List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons] at *; omega
theorem hc_len (i x) : (hc i x).length = 32 := by simp [hc]
theorem block_ok {y hh x cs} (l : y < 2 ^ 32) (h : hh.length = 32) (u : [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32]) (e : cs.length = 12)
    (k : ∀ x ∈ cs, x.length < 2 ^ 28) : let b := block y hh x cs; cols b = some cs ∧ (0 < b.length ∧ b.length ≤ 244 + (cs.map List.length).sum) ∧ val (b.take 4) = y ∧
    sub b 4 32 = hh ∧ sub b 36 64 = x.r.2.1 ∧ sub b 100 32 = x.F.nr.1 ∧ sub b 132 32 = x.zd ∧ sub b 164 32 = hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) ∧ b.drop 196 = body cs := by
  simp only [List.map, List.cons.injEq] at u
  have d1 : (block y hh x cs).drop 4 = _ := List.drop_left' (le_len _ _)
  have d2 : (block y hh x cs).drop (4 + 32) = _ := List.drop_drop.symm.trans ((congrArg _ d1).trans (List.drop_left' h))
  have d3 : (block y hh x cs).drop (36 + 64) = _ := List.drop_drop.symm.trans ((congrArg _ d2).trans (List.drop_left' u.1))
  have d4 : (block y hh x cs).drop (100 + 32) = _ := List.drop_drop.symm.trans ((congrArg _ d3).trans (List.drop_left' u.2.2.1))
  have d5 : (block y hh x cs).drop (132 + 32) = _ := List.drop_drop.symm.trans ((congrArg _ d4).trans (List.drop_left' u.2.2.2.1))
  have d6 : (block y hh x cs).drop (164 + 32) = _ := List.drop_drop.symm.trans ((congrArg _ d5).trans (List.drop_left' (hc_len _ _)))
  have := body_len cs k
  refine ⟨by rw [cols, d6, ← e, StateT.run', many_body cs k]; rfl, by simp [block, h, u, hc_len]; omega, by rw [block, List.take_left' (le_len _ _), ExecLedger.val_le, Nat.mod_eq_of_lt (by omega)],
    by rw [sub, d1, List.take_left' h], by rw [sub, d2, List.take_left' u.1], by rw [sub, d3, List.take_left' u.2.2.1], by rw [sub, d4, List.take_left' u.2.2.2.1],
    by rw [sub, d5, List.take_left' (hc_len _ _)], d6⟩
end ByteValidator.LedgerBytes
