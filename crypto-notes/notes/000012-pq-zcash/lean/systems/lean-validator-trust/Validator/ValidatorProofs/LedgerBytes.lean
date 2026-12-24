import Mathlib
import Validator.ValidatorProofs.LedIface
/-! Bytes, framing, time, trees, files, notes under 'no pair'. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
@[simp] theorem le_len : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg (· + 1) (le_len k _)
@[simp] theorem zero_len (n) : (zero n).length = n := List.length_replicate
@[simp] theorem H_len (s) : (H s).length = 64 := xof_len ..
theorem val_le : ∀ k n, val (le k n) = n % 256 ^ k
  | 0, n => by simp [le, val, Nat.mod_one]
  | k + 1, n => by rw [le, val, val_le k, pow_succ', Nat.mod_mul]; rfl
theorem le_inj {k a b} (ha : a < 256 ^ k) (hb : b < 256 ^ k) (e : le k a = le k b) : a = b := by
  have := congrArg val e; rwa [val_le, val_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem val_lt : ∀ s : Str, val s < 256 ^ s.length
  | [] => Nat.one_pos
  | b :: s => by have := val_lt s; have := b.2; rw [val, List.length_cons, pow_succ]; omega
theorem frame_inj {t i d t' i' d'} (h : t < 32 ∧ i < 2 ^ 51) (h' : t' < 32 ∧ i' < 2 ^ 51) (e : frame t i d = frame t' i' d') :
    (t = t' ∧ i = i') ∧ (d.length = d'.length → d = d') := by
  obtain ⟨a, b⟩ := List.append_inj' e (by simp)
  have := le_inj (by omega) (by omega) b
  exact ⟨by omega, fun l => (List.append_inj a l).1⟩
theorem two_inj {t i a b t' i' a' b'} (h : t < 32 ∧ i < 2 ^ 51) (h' : t' < 32 ∧ i' < 2 ^ 51) (e : two t i a b = two t' i' a' b') :
    (t = t' ∧ i = i') ∧ (a.length = a'.length → b.length = b'.length → a = a' ∧ b = b') :=
  (frame_inj h h' e).imp_right fun k l l' => by
    obtain ⟨x, y⟩ := List.append_inj' (k (by simp [l, l'])) l'
    exact ⟨(List.append_inj x l).1, y⟩
/-- No two strings of S have hashes that agree under g. -/
def No (g : Str → Str) (S : Str → Prop) : Prop := ∀ ⦃s⦄, S s → ∀ ⦃s'⦄, S s' → g (H s) = g (H s') → s = s'
theorem no_of {g S} (h : ¬ Pair g S) : No g S := fun s a s' b e => by_contra fun n => h ⟨s, s', a, b, n, e⟩
theorem No.full {g S} (h : No g S) {s s'} (a : S s) (b : S s') (e : H s = H s') : s = s' := h a b (congrArg g e)
theorem No.c32 {S} (h : No nmf S) {s s'} (a : S s) (b : S s') (e : (H s).take 32 = (H s').take 32) : s = s' := h a b (by rw [nmf, nmf, e])
theorem No.name {S} (h : No nmf S) {y y'} (a : S (two 12 0 y [])) (b : S (two 12 0 y' [])) (l : y.length = y'.length) (e : name y = name y') : y = y' :=
  ((two_inj (by omega) (by omega) (h a b e)).2 l rfl).1
@[simp] theorem name_len (y) : (name y).length = 32 := le_len _ _
variable {c : Cfg} {Kn : Str → Prop}
@[simp] theorem cm_len (o : Note) : (o.cm c).length = 62 := by simp [Note.cm]
@[simp] theorem kx_len (o : Note) : (o.kx c).length = 32 := by simp [Note.kx]
@[simp] theorem wd_len (y b) : (wd y b).length = y.length + 2 := by simp [wd]
theorem wd_inj {y y' b b'} (h : b < 4096) (h' : b' < 4096) (e : wd y b = wd y' b') : y = y' ∧ b = b' := by
  obtain ⟨u, v⟩ := List.append_inj' e (by simp)
  have := le_inj (by omega) (by omega) v
  exact ⟨u, by omega⟩
theorem wd_ne {y b} (h : b < 4096) : wd y b ≠ zero 64 := fun e => by
  have := le_inj (by omega) (by omega) (List.append_inj' (e.trans (show zero 64 = zero 62 ++ le 2 0 from rfl)) (by simp)).2
  omega
theorem cmc_inj {ow a j v ow' a' j' v'} (h : v < 2 ^ 51) (h' : v' < 2 ^ 51) (e : cmc c ow a j v = cmc c ow' a' j' v') : v = v' ∧
    (ow.length = ow'.length → a.length = a'.length → j < 256 → j' < 256 → ow = ow' ∧ a = a' ∧ j = j') :=
  (two_inj ⟨by omega, h⟩ ⟨by omega, h'⟩ e).imp And.right fun k l l' r r' => by
    obtain ⟨x, y⟩ := k l (by simp [l'])
    obtain ⟨u, v⟩ := List.append_inj (List.append_cancel_right y) l'
    exact ⟨x, u, le_inj r r' v⟩
theorem bn_inj {i d i' d'} (h : i < 2 ^ 40) (h' : i' < 2 ^ 40) (e : bn i d = bn i' d') : i = i' ∧ (d.length = d'.length → d = d') :=
  (frame_inj (by omega) (by omega) e).imp_left fun x => by omega
theorem flat_inj : ∀ {l l' : List Str}, (∀ a ∈ l, a.length = 32) → (∀ a ∈ l', a.length = 32) → l.length = l'.length →
    l.flatten.length = l'.flatten.length ∧ (l.flatten = l'.flatten → l = l')
  | [], [], _, _, _ => ⟨rfl, fun _ => rfl⟩
  | a :: l, b :: l', h, h', e => by
    obtain ⟨x, y⟩ := flat_inj (fun a m => h a (.tail _ m)) (fun a m => h' a (.tail _ m)) (Nat.succ.inj e)
    have := (h a (.head _)).trans (h' b (.head _)).symm
    exact ⟨by rw [List.flatten_cons, List.flatten_cons, List.length_append, List.length_append, x, this],
      fun z => by obtain ⟨u, v⟩ := List.append_inj z this; rw [u, y v]⟩
/-! Time -/
theorem era_mono {s t : ℕ} (h : s ≤ t) : c.era s ≤ c.era t := Nat.div_le_div_right h
theorem ix_le {l t : ℕ} (h : l ≤ t) : c.ix l ≤ c.era t := Nat.div_le_div_right (by omega)
theorem era_window (ok : c.Ok) {l t : ℕ} (h0 : l ≤ t) (h : t < l + c.life) : c.era t = c.ix l ∨ (c.pb l = true ∧ c.era t = c.ix l + 1) := by
  have h1 := ix_le (c := c) h0
  have h2 : c.era t < c.ix l + 2 := (Nat.div_lt_iff_lt_mul ok.E).mpr (by
    have := Nat.lt_mul_div_succ (l - c.lag) ok.E
    have := ok.lag
    unfold Cfg.ix; rw [Nat.add_mul, mul_comm]; rw [Nat.mul_add] at *; omega)
  have h3 : c.era t ≤ c.era (l + c.life - 1) := era_mono (by omega)
  by_cases e : c.era t = c.ix l
  · exact Or.inl e
  · exact Or.inr ⟨by simp only [Cfg.pb, decide_eq_true_eq]; omega, by omega⟩
/-! Trees -/
theorem tn_len {t lf} (l : ∀ p, (lf p).length = 64) : ∀ d p, (tn t lf d p).length = 64
  | 0, p => l p
  | _ + 1, _ => H_len _
theorem descend (nc : No (·.take 62) Kn) {t lf y} (ht : t < 32) (l : ∀ p, (lf p).length = 64) : ∀ n p, n < 64 →
    (∀ d < n, ∀ p, Kn (two t (d + 1) (tn t lf d (2 * p)) (tn t lf d (2 * p + 1)))) → Climbs Kn t y n (tn t lf n p) → ∃ q, y = lf q
  | 0, p, _, _, h => ⟨p, h⟩
  | n + 1, p, u, k, ⟨a, b, la, lb, m, e, h⟩ => by
    obtain ⟨rfl, rfl⟩ := (two_inj (by omega) (by omega) (nc.full m (k n (by omega) p) e.symm)).2 (la.trans (tn_len l _ _).symm) (lb.trans (tn_len l _ _).symm)
    exact h.elim (descend nc ht l n _ (by omega) fun d x => k d (by omega)) (descend nc ht l n _ (by omega) fun d x => k d (by omega))
/-! Files -/
theorem no_gap (l : List ℕ) (top j x : ℕ) (h1 : (0 :: l.mergeSort).getD j top < x) (h2 : x < (0 :: l.mergeSort).getD (j + 1) top) : x ∉ l := by
  intro hx
  have hs : (0 :: l.mergeSort).Pairwise (· ≤ ·) := List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,
    (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (fun a b c => by simp; omega) (fun a b => by simp; omega) l).imp (by simp)⟩
  have hm : x ∈ 0 :: l.mergeSort := List.mem_cons_of_mem _ (List.mem_mergeSort.mpr hx)
  generalize 0 :: l.mergeSort = s at *
  replace hs := List.pairwise_iff_getElem.mp hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  by_cases k : j < s.length
  · rw [List.getD_eq_getElem _ _ k] at h1
    have ij : j < i := by
      by_contra c'
      rcases Nat.eq_or_lt_of_le (not_lt.mp c') with e | e
      · subst e; omega
      · have := hs i j hi k e; omega
    rw [List.getD_eq_getElem _ _ (by omega)] at h2
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ij) with e | e
    · subst e; exact lt_irrefl _ h2
    · have := hs (j + 1) i (by omega) hi e; omega
  · rw [List.getD_eq_default _ _ (by omega)] at h1 h2; omega
variable {ch : Chain}
theorem pad_eq (f) : ∀ d p, (ch.file c f).length < p → tn 25 (H ∘ ch.flc c f) d p = padN d
  | 0, p, h => by
    have k : ∀ j, (ch.file c f).length < j → ch.key c f j = List.replicate 32 255 := fun j l => by
      rw [Chain.key, List.getD_eq_default _ _ (by simp; omega)]; decide +kernel
    rw [tn, padN, Function.comp, Chain.flc, k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega)]; rfl
  | d + 1, p, h => by rw [tn, padN, pad_eq f d _ (by omega), pad_eq f d _ (by omega)]
theorem absent (nc : No (·.take 62) Kn) {cl} (pub : ∀ s, ch.Pub c cl s → Kn s) {f r y} (l : ∀ z ∈ ch.file c f, z.length = 32)
    (tops : ∀ i < ntops r, topAt r i = tn 25 (H ∘ ch.flc c f) 19 i) (h : Absent Kn r y) : y ∉ ch.file c f := by
  obtain ⟨k, len, ⟨i, i3, g⟩, m, T, hT, cb⟩ := h
  obtain ⟨p, rfl⟩ : ∃ p, T = tn 25 (H ∘ ch.flc c f) 19 p :=
    hT.elim (fun ⟨i, a, b⟩ => ⟨i, b.trans (tops i a)⟩) fun e => ⟨_, e.trans (pad_eq f 19 _ (Nat.lt_succ_self _)).symm⟩
  obtain ⟨q, e⟩ := descend nc (by omega) (fun _ => H_len _) 19 p (by omega) (fun d x p => pub _ (.fn x)) cb
  have e := (frame_inj (by omega) (by omega) (nc.full m (pub _ .fl) e)).2 (by simp [len, Chain.key])
  obtain ⟨e, e3⟩ := List.append_inj' e (by simp [len, Chain.key])
  obtain ⟨e, e2⟩ := List.append_inj' e (by simp [len, Chain.key])
  obtain ⟨e0, e1⟩ := List.append_inj' e (by simp [len, Chain.key])
  have v : ∀ j, val (ch.key c f j) = (0 :: ((ch.file c f).map val).mergeSort).getD j (2 ^ 256 - 1) := fun j => by
    rw [Chain.key, val_le, Nat.mod_eq_of_lt]
    rcases Nat.lt_or_ge j (0 :: ((ch.file c f).map val).mergeSort).length with x | x
    · rw [List.getD_eq_getElem _ _ x]
      rcases List.mem_cons.1 (List.getElem_mem x) with u | u
      · rw [u]; norm_num
      · obtain ⟨z, a, b⟩ := List.mem_map.1 (List.mem_mergeSort.1 u)
        rw [← b, ← l z a]; exact val_lt z
    · rw [List.getD_eq_default _ _ x]; norm_num
  refine fun hy => no_gap _ (2 ^ 256 - 1) (3 * q + i) (val y) ?_ ?_ (List.mem_map_of_mem hy) <;> rw [← v] <;> interval_cases i
  exacts [e0 ▸ g.1, e1 ▸ g.1, e2 ▸ g.1, e1 ▸ g.2, e2 ▸ g.2, e3 ▸ g.2]
/-! Notes -/
def Has (c : Cfg) (Kn : Str → Prop) (o : Note) : Prop := o.Fits ∧ ∀ s ∈ [o.nkc c, o.pkc c, o.owc c, o.call c], Kn s
theorem note_eq (nc : No (·.take 62) Kn) {o o' : Note} (h : Has c Kn o) (h' : Has c Kn o') (e : o.cm c = o'.cm c) : o = o' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, h⟩ := h
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, h'⟩ := h'
  simp only [List.forall_mem_cons] at h h'
  obtain ⟨v, e1⟩ := cmc_inj a6 b6 (nc h.2.2.2.1 h'.2.2.2.1 e)
  obtain ⟨e1, a, j⟩ := e1 (by simp) (by omega) a5 b5
  obtain ⟨r, e2⟩ := (two_inj (by omega) (by omega) (nc.full h.2.2.1 h'.2.2.1 e1)).2 (by omega) (by simp)
  obtain ⟨k, e3⟩ := (two_inj (by omega) (by omega) (nc.full h.2.1 h'.2.1 e2)).2 (by omega) (by simp)
  obtain ⟨n, -⟩ := (two_inj (by omega) (by omega) (nc.full h.1 h'.1 e3)).2 (by omega) rfl
  cases o; cases o'; simp_all
theorem yc_inj {o o' : Note} {f f'} (h : f < 2 ^ 51) (h' : f' < 2 ^ 51) (e : o.yc c f = o'.yc c f') : o.cm c = o'.cm c :=
  (wd_inj (by omega) (by omega) ((two_inj ⟨by omega, h⟩ ⟨by omega, h'⟩ e).2 (by simp) (by simp)).2).1
theorem yc_ne {o : Note} {s f f'} (h : f < 2 ^ 51) (h' : f' < 2 ^ 51) : dmc c s f ≠ o.yc c f' := fun e =>
  absurd (two_inj ⟨by omega, h⟩ ⟨by omega, h'⟩ e).1.1 (by omega)
theorem idw_len {ids : List Str} (h : ∀ i ∈ ids, i.length = 38) : (idw ids).length = 64 := by
  cases ids with
  | nil => rfl
  | cons a l => simp [idw, zf, h a (.head _)]
theorem idw_inj {a l} {ids : List Str} (la : a.length = 38) (h : ∀ i ∈ ids, i.length = 38) (e : idw (a :: l) = idw ids) : a ∈ ids := by
  cases ids with
  | nil => exact absurd (List.append_inj' (e.trans (show zero 64 = zero 63 ++ [0] from rfl)) rfl).2 (by decide)
  | cons b l' => exact (List.append_inj (List.append_cancel_right e) (la.trans (h b (.head _)).symm)).1 ▸ .head _
end ByteValidator.ExecLedger
