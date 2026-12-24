import Validator.ValidatorProofs.CoreIface
/-! The form on logs: calls read only the points they list; a last point fixes its input; what a point holds was asked before it. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.CallFormat
open SealLevels
variable {g g0 g' : Log} {a : ℕ}
def Inj (g : Log) : Prop := ∀ p p' y y', g p = some y → g p' = some y' → lab y = lab y' → p = p'
theorem go_sub : ∀ {k i f r c p d o z}, gbGo g a k i f r c p d o = some z → o ⊆ z.2
  | 0, _, _, _, _, _, _, _, _, h => by cases h; exact fun _ => id
  | _ + 1, _, _, _, _, _, _, _, _, h => by
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact fun _ m => go_sub h (.tail _ m)
theorem go_loc : ∀ {k i f r c p d o z}, gbGo g a k i f r c p d o = some z → (∀ q ∈ z.2, g0 q = g q) → gbGo g0 a k i f r c p d o = some z
  | 0, _, _, _, _, _, _, _, _, h, _ => h
  | _ + 1, _, _, _, _, _, _, _, _, h, e => by
    obtain ⟨y, x, h⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨y, (e _ (go_sub h (.head _))).trans x, go_loc h e⟩
theorem dig_iff {ro s z} : ByteValidator.dig g a ro s = some z ↔ ∃ u y, gb g a ro s = some u ∧ g u.1 = some y ∧ z = (lab y, u.1 :: u.2) := by
  simp only [ByteValidator.dig, Option.bind_eq_some_iff, Option.map_eq_some_iff, exists_and_left, eq_comm (a := z)]; rfl
theorem dig_loc {ro s z} (h : ByteValidator.dig g a ro s = some z) (e : ∀ q ∈ z.2, g0 q = g q) : ByteValidator.dig g0 a ro s = some z := by
  obtain ⟨u, y, p, q, rfl⟩ := dig_iff.1 h
  exact dig_iff.2 ⟨u, y, go_loc p fun _ m => e _ (.tail _ m), (e _ (.head _)).trans q, rfl⟩
theorem nr_iff {pid r rs z} : nrOf g pid (r :: rs) = some z ↔ ∃ u y v, nrOf g pid rs = some u ∧ ByteValidator.dig g 1 rRec r = some y ∧
    ByteValidator.dig g 1 rNr (le 4 rs.length ++ u.1 ++ y.1) = some v ∧ z = (v.1, v.2 ++ y.2 ++ u.2) := by
  simp only [nrOf, nrStep, Option.bind_eq_some_iff, Option.map_eq_some_iff, exists_and_left, eq_comm (a := z)]
theorem nr_loc {pid} : ∀ {rs z}, nrOf g pid rs = some z → (∀ q ∈ z.2, g0 q = g q) → nrOf g0 pid rs = some z
  | [], _, h, e => dig_loc h e
  | _ :: _, _, h, e => by
    obtain ⟨u, y, v, p, q, r, rfl⟩ := nr_iff.1 h
    exact nr_iff.2 ⟨u, y, v, nr_loc p fun _ m => e _ (by simp [m]), dig_loc q fun _ m => e _ (by simp [m]), dig_loc r fun _ m => e _ (by simp [m]), rfl⟩
theorem lab_len (y : Ans) : (lab y).length = 32 := by simp [lab, (y 0).2]
theorem lnk_len (y : Ans) : (lnk y).length = 32 := by simp [lnk, (y 0).2]
theorem cv_len (y : Ans) : ((y 0).1.take 40).length = 40 := by simp [(y 0).2]
theorem dig_len {ro s z} (h : ByteValidator.dig g a ro s = some z) : z.1.length = 32 := by
  obtain ⟨_, y, -, -, rfl⟩ := dig_iff.1 h; exact lab_len y
theorem nr_len {pid} : ∀ {rs z}, nrOf g pid rs = some z → z.1.length = 32
  | [], _, h => dig_len h
  | _ :: _, _, h => by obtain ⟨u, y, v, -, -, r, rfl⟩ := nr_iff.1 h; exact dig_len (z := v) r
theorem zf_self {n} {s : Str} (h : s.length = n) : zf n s = s := by simp [zf, h, zero]
theorem gpt_8 (f r i c p) : (gpt a f r i c p).drop 8 = c ++ zf 80 p := by
  rw [gpt, List.append_assoc, List.drop_left' (by simp)]
theorem gpt_48 (f r i) {c} (p) (h : c.length = 40) : (gpt a f r i c p).drop 48 = zf 80 p := List.drop_left' (by simp [h])
/-- The state (f, r, c, p) has absorbed s. -/
inductive Abs (g : Log) (a : ℕ) : ℕ → ℕ → Str → Str → Str → Prop
  | first {c s} : c.length = 40 → s.length ≤ 80 → Abs g a 1 s.length c s s
  | next {f r i c p s y d} : Abs g a f r c p s → g (gpt a f r i c p) = some y → d.length = 80 → Abs g a 0 0 ((y 0).1.take 40) d (s ++ d)
theorem Abs.wf {f r c p s} (h : Abs g a f r c p s) : c.length = 40 ∧ f ≤ 1 ∧ r ≤ 80 := by
  cases h with
  | first x y => exact ⟨x, le_rfl, y⟩
  | next => exact ⟨cv_len _, by omega, by omega⟩
theorem Abs.uniq (b : Inj g) {f r c p s} (h : Abs g a f r c p s) : ∀ {f' r' c' p' s' e i i'}, Abs g a f' r' c' p' s' → e ≤ 2 →
    gpt a (f + e) r i c p = gpt a (f' + e) r' i' c' p' → s = s' := by
  have key : ∀ {f r c p s f' r' c' p' s' e i i'}, Abs g a f r c p s → Abs g a f' r' c' p' s' → e ≤ 2 →
      gpt a (f + e) r i c p = gpt a (f' + e) r' i' c' p' → f = f' ∧ r = r' ∧ c = c' ∧ zf 80 p = zf 80 p' := fun h h' l x => by
    obtain ⟨a1, a2, a3⟩ := h.wf
    obtain ⟨b1, b2, b3⟩ := h'.wf
    have y := List.append_inj ((gpt_8 ..).symm.trans ((congrArg _ x).trans (gpt_8 ..))) (a1.trans b1.symm)
    simp only [gpt, List.append_assoc] at x
    have x := List.append_inj (List.append_inj x rfl).2 rfl
    have := le_inj (by omega) (by omega) x.1
    exact ⟨by omega, le_inj (by omega) (by omega) (List.append_inj x.2 rfl).1, y⟩
  induction h with
  | first x y =>
    intro _ _ _ _ _ _ _ _ h' l e
    obtain ⟨rfl, u, -, v⟩ := key (.first x y) h' l e
    cases h'
    exact (List.append_inj v u).1
  | next x y z ih =>
    intro _ _ _ _ _ _ _ _ h' l e
    obtain ⟨rfl, -, u, v⟩ := key (.next x y z) h' l e
    cases h' with
    | next x' y' z' =>
      rw [zf_self z, zf_self z'] at v
      rw [v, ih x' (Nat.zero_le _) (b _ _ _ _ y y' (by simpa [lab, List.take_take] using congrArg (List.take 32) u))]
theorem go_abs : ∀ {k i f r c p d o z s}, gbGo g a k i f r c p d o = some z → Abs g a f r c p s → d.length = 80 * k →
    ∃ f' r' c' p', z.1 = gpt a (f' + 2) r' 0 c' p' ∧ Abs g a f' r' c' p' (s ++ d)
  | 0, _, _, _, _, _, _, _, _, _, h, x, l => by cases h; rw [List.length_eq_zero_iff.1 l, List.append_nil]; exact ⟨_, _, _, _, rfl, x⟩
  | k + 1, _, _, _, _, _, d, _, _, s, h, x, l => by
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    have := go_abs h (x.next e (by simp; omega)) (by simp; omega)
    rwa [List.append_assoc, List.take_append_drop] at this
theorem gb_abs {ro s z} (h : gb g a ro s = some z) (l : ro.length = 40) : ∃ f r c p, z.1 = gpt a (f + 2) r 0 c p ∧ Abs g a f r c p s := by
  have x := Abs.first (g := g) (a := a) (s := s.take (s.length - 80 * ((s.length - 1) / 80))) l (by simp; omega)
  rw [List.length_take, min_eq_left (Nat.sub_le _ _)] at x
  have := go_abs h x (by simp; omega)
  rwa [List.take_append_drop] at this
theorem gb_inj (b : Inj g) {ro s s' z z'} (l : ro.length = 40) (h : gb g a ro s = some z) (h' : gb g a ro s' = some z') (e : z.1 = z'.1) : s = s' := by
  obtain ⟨_, _, _, _, x, y⟩ := gb_abs h l
  obtain ⟨_, _, _, _, x', y'⟩ := gb_abs h' l
  exact y.uniq b y' le_rfl (x.symm.trans (e.trans x'))
theorem dig_inj (b : Inj g) {ro s s' z z'} (l : ro.length = 40) (h : ByteValidator.dig g a ro s = some z) (h' : ByteValidator.dig g a ro s' = some z') (e : z.1 = z'.1) : s = s' := by
  obtain ⟨_, _, p, q, rfl⟩ := dig_iff.1 h
  obtain ⟨_, _, p', q', rfl⟩ := dig_iff.1 h'
  exact gb_inj b l p p' (b _ _ _ _ q q' e)
theorem roles : rNx.length = 40 ∧ rNr.length = 40 ∧ rRec.length = 40 ∧ rQ.length = 40 := by decide +kernel
theorem nr_inj (b : Inj g) {pid : Str} (lp : pid.length = 31) : ∀ {rs rs' z z'}, nrOf g pid rs = some z → nrOf g pid rs' = some z' → z.1 = z'.1 → rs = rs'
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, h', e | _ :: _, [], _, _, h', h, e => by
    obtain ⟨u, y, v, p, q, r, rfl⟩ := nr_iff.1 h'
    have := congrArg List.length (dig_inj b roles.2.1 h r (by first | exact e | exact e.symm))
    simp [zf, lp, nr_len p, dig_len q] at this
  | _ :: _, _ :: _, _, _, h, h', e => by
    obtain ⟨u, y, v, p, q, r, rfl⟩ := nr_iff.1 h
    obtain ⟨u', y', v', p', q', r', rfl⟩ := nr_iff.1 h'
    have x := List.append_inj (dig_inj b roles.2.1 r r' e) (by simp [nr_len p, nr_len p'])
    rw [dig_inj b roles.2.2.1 q q' x.2, nr_inj b lp p p' (List.append_inj x.1 (by simp)).2]
/-- The last 64 bytes of a long input end its last point. -/
theorem gb_tail {ro s t z} (h : gb g a ro (s ++ t) = some z) (l : ro.length = 40) (ls : 16 < s.length) (lt : t.length = 64) : z.1.drop 64 = t := by
  obtain ⟨_, _, _, _, x, y⟩ := gb_abs h l
  rw [x, show 64 = 48 + 16 from rfl, ← List.drop_drop, gpt_48 _ _ _ _ y.wf.1]
  generalize e : s ++ t = w at y
  cases y with
  | first _ u => rw [← e, List.length_append] at u; omega
  | next _ _ u =>
    rw [zf_self u]
    exact (List.append_inj' (e.trans ((congrArg (_ ++ ·) (List.take_append_drop 16 _).symm).trans (List.append_assoc ..).symm)) (by simp [lt, u])).2.symm
/-- Bf p q: p was asked before q, if q holds a digest or a link of p's answer. -/
structure Ord (g : Log) (Bf : Pt → Pt → Prop) : Prop where
  trans : ∀ {p q r}, Bf p q → Bf q r → Bf p r
  win : ∀ {p y q} o, g p = some y → o ∈ [8, 48, 52, 64, 80, 84, 96] → (q.drop o).take 32 = lab y ∨ (q.drop o).take 32 = lnk y → Bf p q
  str : ∀ {p y q q0 z}, g p = some y → g q0 = some z → (q.drop 8).take 32 = lab z → q0.drop 112 ++ (q.drop 48).take 16 = lnk y → Bf p q
variable {Bf : Pt → Pt → Prop} (O : Ord g Bf)
theorem cv_lab (f r i) (y : Ans) (p) : ((gpt a f r i ((y 0).1.take 40) p).drop 8).take 32 = lab y := by
  rw [gpt_8, List.take_append_of_le_length (by simp [(y 0).2]), List.take_take]; rfl
include O
theorem go_cur {x} : ∀ {k i f r c p d o z}, gbGo g a k i f r c p d o = some z → (∀ f i, Bf x (gpt a f r i c p)) → Bf x z.1
  | 0, _, _, _, _, _, _, _, _, h, u => by cases h; exact u _ _
  | _ + 1, _, _, _, _, _, _, _, _, h, u => by
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    exact go_cur h fun _ _ => O.trans (u _ _) (O.win 8 e (by simp) (.inl (cv_lab ..)))
theorem go_all : ∀ {k i f r c p d o z}, gbGo g a k i f r c p d o = some z → ∀ q ∈ z.2, q ∈ o ∨ Bf q z.1
  | 0, _, _, _, _, _, _, _, _, h, _, m => by cases h; exact .inl m
  | _ + 1, _, _, _, _, _, _, _, _, h, q, m => by
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    rcases go_all h q m with (_ | ⟨_, u⟩) | u
    exacts [.inr (go_cur O h fun _ _ => O.win 8 e (by simp) (.inl (cv_lab ..))), .inl u, .inr u]
theorem go_at {x} : ∀ {k t i f r c p d o z}, gbGo g a k i f r c p d o = some z → t < k → c.length = 40 → (∀ q0 y f i, g q0 = some y →
    q0.drop 48 = zf 80 (if t = 0 then p else (d.drop (80 * (t - 1))).take 80) → Bf x (gpt a f 0 i ((y 0).1.take 40) ((d.drop (80 * t)).take 80))) → Bf x z.1
  | _ + 1, 0, _, _, _, _, _, _, _, _, h, _, l, u => by
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    exact go_cur O h fun _ _ => u _ _ _ _ e (gpt_48 _ _ _ _ l)
  | _ + 1, t + 1, _, _, _, _, _, d, _, _, h, lt, _, u => by
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    refine go_at h (t := t) (by omega) (cv_len _) fun q0 y f i a b => ?_
    rw [List.drop_drop, show 80 + 80 * t = 80 * (t + 1) by omega]
    refine u _ _ _ _ a (b.trans (congrArg _ ?_))
    cases t; exacts [rfl, by simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]]
/-- A digest or link of x's answer at byte o = r + 80 t + u of the input, r the length of its first block, puts x before the last point. -/
theorem gb_win {ro s z x y} (h : gb g a ro s = some z) (l : ro.length = 40) (e : g x = some y) (t u o : ℕ) (hu : u ∈ [0, 16, 32, 48])
    (ho : o = s.length - 80 * ((s.length - 1) / 80) + 80 * t + u) (lt : t < (s.length - 1) / 80) (k : (s.drop o).take 32 = lab y ∨ (s.drop o).take 32 = lnk y) :
    Bf x z.1 := go_at O h lt l fun _ _ _ _ _ _ => O.win (48 + u) e (by simp at hu ⊢; omega) (by
  rw [← List.drop_drop, gpt_48 _ _ _ _ (cv_len _), zf_self (by simp; omega), List.drop_take, List.take_take, List.drop_drop, List.drop_drop,
    min_eq_left (by simp at hu; omega), ← Nat.add_assoc, ← ho]
  exact k)
theorem gb_str {ro s z x y} (h : gb g a ro s = some z) (l : ro.length = 40) (e : g x = some y) (ls : s.length = 512) (k : (s.drop 96).take 32 = lnk y) :
    Bf x z.1 := go_at O h (t := 1) (by omega) l fun q0 _ _ _ u v => O.str e u (cv_lab ..) (by
  rw [show 112 = 48 + 64 from rfl, ← List.drop_drop, v, gpt_48 _ _ _ _ (cv_len _), if_neg one_ne_zero, zf_self (by simp; omega), zf_self (by simp; omega), ← k, ls]
  simp only [List.drop_take, List.take_take, List.drop_drop]
  exact (List.take_add (i := 16) (j := 16)).symm ▸ by simp [List.drop_drop])
omit O in
/-- z.1 is the digest of a point that is, or comes after, each point of z.2. -/
def Top (g : Log) (Bf : Pt → Pt → Prop) (z : Str × List Pt) : Prop := ∃ p y, g p = some y ∧ z.1 = lab y ∧ ∀ d ∈ z.2, d = p ∨ Bf d p
theorem Top.bf {z q} (h : Top g Bf z) (k : ∀ p y, g p = some y → z.1 = lab y → Bf p q) : ∀ d ∈ z.2, Bf d q := by
  obtain ⟨p, y, a, b, c⟩ := h
  exact fun d m => (c d m).elim (· ▸ k p y a b) (O.trans · (k p y a b))
theorem dig_top {ro s z} (h : ByteValidator.dig g a ro s = some z) : Top g Bf z := by
  obtain ⟨u, y, p, q, rfl⟩ := dig_iff.1 h
  exact ⟨_, y, q, rfl, fun d m => (List.mem_cons.1 m).imp_right fun m => (go_all O p d m).resolve_left nofun⟩
theorem nr_top {pid} : ∀ {rs z}, nrOf g pid rs = some z → Top g Bf z
  | [], _, h => dig_top O h
  | _ :: rs, _, h => by
    obtain ⟨u, y, v, p, q, r, rfl⟩ := nr_iff.1 h
    obtain ⟨w, b, t, e, rfl⟩ := dig_iff.1 r
    have l : (le 4 rs.length ++ u.1 ++ y.1).length = 68 := by simp [nr_len p, dig_len q]
    simp only [gb, l] at t
    rw [List.take_of_length_le l.le] at t
    cases t
    refine ⟨_, b, e, rfl, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun d m => .inl (List.mem_singleton.1 m), fun d m => .inr
      ((dig_top O q).bf O (fun _ _ e k => O.win 84 e (by simp) (.inl ?_)) d m)⟩, fun d m => .inr
      ((nr_top p).bf O (fun _ _ e k => O.win 52 e (by simp) (.inl ?_)) d m)⟩⟩
    · rw [show 84 = 48 + 36 from rfl, ← List.drop_drop, gpt_48 _ _ _ _ roles.2.1, zf, List.append_assoc, List.drop_left' (by simp [nr_len p]),
        List.take_left' (dig_len q), k]
    · rw [show 52 = 48 + 4 from rfl, ← List.drop_drop, gpt_48 _ _ _ _ roles.2.1, zf, List.append_assoc, List.append_assoc, List.drop_left' (by simp),
        List.take_left' (nr_len p), k]
end ByteValidator.CallFormat
