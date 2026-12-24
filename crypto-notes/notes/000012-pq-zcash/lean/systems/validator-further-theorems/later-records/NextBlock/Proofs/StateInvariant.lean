import NextBlock.Proofs.LedgerInterface
import Acceptance.AcceptanceProofs.WalletWitness
import Validator.ValidatorProofs.Glue
/-! What V's state holds after any chain. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
section
variable {α β σ : Type}
def Ends (P : α → Prop) (x : Except String α) : Prop := ∀ r, x = .ok r → P r
theorem Ends.bind {P : β → Prop} {x : Except String α} {f} (h : ∀ a, x = .ok a → Ends P (f a)) : Ends P (x >>= f) := fun r e => let ⟨a, u, v⟩ := bind_ok.1 e; h a u r v
theorem Ends.pure {P : α → Prop} {a} (h : P a) : Ends P (pure a) := fun _ e => pure_ok.1 e ▸ h
theorem Ends.throw {P : α → Prop} {e} : Ends P (throw e) := nofun
theorem need_ok {p e u} (h : need p e = .ok u) : p := by cases p; exacts [(nomatch h), rfl]
theorem for_sum {f : α → σ → Except String (ForInStep σ)} (φ : σ → ℤ) (w : α → ℤ) (h : ∀ a s, Ends (fun r => ∃ s', r = .yield s' ∧ φ s' = φ s - w a) (f a s)) :
    ∀ (l : List α) s, Ends (φ · = φ s - (l.map w).sum) (forIn l s f)
  | [], _ => .pure (by simp)
  | a :: l, s => by
    rw [List.forIn_cons]
    refine .bind fun r e x y => ?_
    obtain ⟨s', rfl, u⟩ := h a s r e
    rw [for_sum φ w h l s' x y, u, List.map_cons, List.sum_cons, sub_sub]
theorem many_len {p : Rd α} : ∀ {n s l s'}, many p n s = some (l, s') → l.length = n
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, _, _, _, h => by
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    exact congrArg _ (many_len e)
end
variable {c : Cfg} {net : Net} {g : Log}
theorem more_ok (ru s s') (m : MS) (b) (k : Blk) : Ends (fun m' : MS => m'.hh = hc 13 ((c.br s.len).bd ++ b.take 196) ∧
    m'.pool = m.pool + ((k.ms.map (·.v)).sum : ℕ) - ((k.ys.zip k.xs).map fun z => z.1.f.vbal + (z.1.f.fee : ℤ)).sum ∧
    ((s.ms ++ k.ms).filter (·.t + c.delay = s.len)).length + (k.ys.map (·.f.n)).sum < ru.r[7]! ∧ 0 ≤ m'.pool) (more c net ru g s s' m b k) := by
  unfold more
  dsimp only
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun r e => .bind fun _ u => ?_
  replace e := for_sum (·.1) (fun z => z.1.f.vbal + z.1.f.fee) (fun a s => by
    repeat' first | exact .pure ⟨_, rfl, rfl⟩ | refine .bind fun _ _ => ?_ | split) _ _ r e
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ p => ?_
  repeat' first | exact .pure ⟨rfl, e, of_decide_eq_true (need_ok u), of_decide_eq_true (need_ok p)⟩ | exact .throw | refine .bind fun _ _ => ?_ | split
theorem rlog_len {s w} (h : rlog s = some w) : w.1.length ≤ 255 := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨⟨sl, _⟩, e, h⟩ := B.1 h
  dsimp only at h
  split at h <;> cases h
  have := many_len e
  rw [List.length_zip]; omega
theorem mines_len {s} : ∀ {fs xs ys}, mines c net g s fs xs = some ys → ys.length ≤ xs.length ∧ ∀ y ∈ ys, y.st.length = (y.f.n + 1) / 2
  | [], _, _, h => by cases h; simp
  | _ :: _, _ :: _, _, h => by
    have B := @Option.bind_eq_some_iff
    obtain ⟨y, e, h⟩ := B.1 h
    obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨Nat.succ_le_succ (mines_len u).1, List.forall_mem_cons.2 ⟨?_, (mines_len u).2⟩⟩
    obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e
    obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, ⟨⟩⟩ := B.1 e
    simp
variable {X : Type} {M : Mods X} {nf : Nets X}
theorem proofs_len {fl k r} (h : proofs M c fl g k = .ok r) (l : ∀ y ∈ k.ys, y.st.length = (y.f.n + 1) / 2) :
    r.1.seals.length ≤ 255 ∧ r.1.octets.length ≤ (k.ys.map (·.f.n)).sum ∧ r.1.apps.length ≤ (k.ys.map (·.f.n)).sum := by
  simp only [proofs, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨os, e1, u, e2, -, -, zs, e3, ap, e4, rfl⟩ := h
  simp only [List.length_map, ← (mapE e3).length_eq, ← (mapO e2).length_eq, ← (mapO e4).length_eq]
  refine ⟨by cases e : rlog k.cols; exacts [Nat.zero_le _, rlog_len e], ?_, (List.length_filter_le _ _).trans
    (List.length_flatMap.trans_le (List.sum_le_sum fun y m => by have := l y m; omega))⟩
  replace e1 := mapO e1
  clear e2 e3 e4
  generalize k.ys = ys at e1 l
  induction e1 with
  | nil => rfl
  | cons a _ ih =>
    have := (mapO a).length_eq; have := l _ (.head _); have := ih fun y m => l y (.tail _ m)
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, List.length_range] at *; omega
theorem zc_len {r pl d w} (h : zc g r pl d = some w) : w.length = 40 := by
  obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨_, -, b⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 b
  exact cv_len y
theorem zf2_len {f} : ∀ {i w l u}, zf2 g f i w l = some u → w.length = 40 → u.length = 40
  | _, _, _ :: _ :: _, _, h, _ => let ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h; zf2_len b (zc_len a)
  | _, _, [_], _, h, _ => zc_len h
  | _, _, [], _, h, l => Option.some.inj h ▸ l
theorem fold_len {α : Type} {f : Str → α → Option Str} (h : ∀ w a u, f w a = some u → u.length = 40) : ∀ (l : List α) {w u}, l.foldlM f w = some u → w.length = 40 → u.length = 40
  | [], _, _, e, l => Option.some.inj e ▸ l
  | _ :: l, _, _, e, _ => let ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 e; fold_len h l b (h _ _ _ a)
theorem add_eq {F G : FS} {r fw N} (h : F.add g r fw N = some G) : G.recs = F.recs ++ [r] ∧ G.fw = fw ∧ G.N = N := by
  rw [FS.add] at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl, rfl⟩
theorem push_all {a a' : Array FS} {f} {P : ℕ → FS → Prop} {e} (h : push a f = some a') (s : a.size = e + 1) (k : ∀ i F, a[i]? = some F → P i F)
    (t : ∀ F G, a[e]? = some F → f F = some G → P (e + 1) G) (i F) (x : a'[i]? = some F) : P i F := by
  rw [push, (back_eq s).1] at h
  obtain ⟨G, u, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Array.getElem?_push] at x
  split at x
  exacts [by cases x; rw [‹i = _›, s]; exact t _ _ (back_eq s).2 u, k i F x]
theorem up_size (t h pad) : ∀ xs, (up t h pad xs).length = (xs.length + 1) / 2
  | _ :: _ :: l => by rw [up, List.length_cons, up_size t h pad l]; simp only [List.length_cons]; omega
  | [_] => by simp [up]
  | [] => rfl
theorem ups_size (t pad) {xs : List Str} {n} (e : xs.length = n + 1) : ∀ h, (ups t pad xs h).length = n / 2 ^ h + 1
  | 0 => by simpa [ups] using e
  | h + 1 => by rw [ups, up_size, ups_size t pad e h, pow_succ, ← Nat.div_div_eq_div_mul]; omega
theorem fls_size : ∀ n k, (fls n k).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg _ (fls_size n _)
theorem rec_any (f) {k : List ℕ} (h : k.length ≤ 2 ^ 29) : ntops (record f k) = k.length / 3 / 2 ^ 19 + 1 ∧ (record f k).length = 136 + 64 * ntops (record f k) := by
  have a := ups_size 25 (padT.getD · []) (fls_size (k.length / 3 + 1) (0 :: k)) 19
  have u : ∀ y ∈ ups 25 (padT.getD · []) (fls (k.length / 3 + 1) (0 :: k)) (18 + 1), _ := up_len _ _ _ _
  unfold record
  simp only
  generalize ups 25 _ _ 19 = tops at *
  generalize List.foldl _ _ _ = rt
  rw [ntops, List.append_assoc, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp), ExecLedger.val_le, Nat.mod_eq_of_lt (by omega)]
  refine ⟨a, ?_⟩
  have : tops.map List.length = .replicate tops.length 64 := List.eq_replicate_iff.2 (by simpa using u)
  simp [zf, this]; omega
theorem file1_sub : ∀ (l : List Slot) {S S'}, l.foldlM (file1 c) S = some S' → ∀ z, S'.contains z → S.contains z ∨ ∃ b ∈ l, z = (c.era b.t, b.filed c)
  | [], _, _, h, _, m => .inl (Option.some.inj h ▸ m)
  | b :: l, _, _, h, z, m => by
    obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 a
    rcases file1_sub l h z m with u | ⟨x, u, v⟩
    · rw [Std.ExtHashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at u
      exact u.symm.imp_right fun u => ⟨b, .head _, u.symm⟩
    · exact .inr ⟨x, .tail _ u, v⟩
theorem slot_filed (ok : c.Ok) {f : Form} (h : f.Ok c) : ∀ b ∈ f.slots c, b.t = f.t ∧ ∃ z ∈ f.filed c, b.filed c = some z := List.forall_mem_map.2 fun i m => by
  have m := List.mem_range.1 m
  have l := h.len.2.2
  refine ⟨rfl, ?_⟩
  rw [Form.filed, Slot.filed]
  dsimp only
  rcases era_window ok h.time.1 h.time.2.1 with e | e
  · have : i < f.nf.length := by split at l <;> omega
    rw [if_pos e, e, Nat.sub_self, Nat.zero_mul]
    exact ⟨_, List.mem_of_getElem? ((List.getElem?_take_of_lt m).trans (List.getElem?_eq_getElem this)), List.getElem?_eq_getElem this⟩
  · have : f.n + i < f.nf.length := by rw [if_pos e.1] at l; omega
    rw [if_neg (by omega), e.2, Nat.add_sub_cancel_left, Nat.one_mul]
    exact ⟨_, List.mem_of_getElem? ((List.getElem?_take_of_lt m).trans (List.getElem?_drop.trans (List.getElem?_eq_getElem this))), List.getElem?_eq_getElem this⟩
theorem fine_len {ch y} (h : ExecLedger.Fine c net g ch y) : (∀ z ∈ y.f.cms, z.length = 62) ∧ ∀ z ∈ y.f.nf, z.length = 32 := by
  have l := h.1.1.len
  have k : ∀ i < y.f.n, ∃ x, Derived c x ch y (i / 2) ∧ (x.cm (i % 2)).length = 62 ∧ ∀ d, (x.nf d (i % 2)).length = 32 := fun i m => by
    obtain ⟨x, a, b⟩ := h.2.2.1 (i / 2) (by omega)
    have := (h.2.2.2 x (List.mem_of_getElem? a)).1.2.1
    simp only [List.map, List.cons.injEq] at this
    exact ⟨x, b, by unfold Stmt.cm; split <;> simp only [this], fun d => by unfold Stmt.nf; split <;> split <;> simp only [this]⟩
  refine ⟨fun z m => ?_, fun z m => ?_⟩ <;> obtain ⟨i, u, rfl⟩ := List.getElem_of_mem m
  · obtain ⟨x, a, b, -⟩ := k i (by omega)
    rwa [a.cm _ (by omega), Nat.div_add_mod, List.getD_eq_getElem _ _ u] at b
  by_cases v : i < y.f.n
  · obtain ⟨x, a, -, b⟩ := k i v
    have := b 0
    rwa [(a.nf _ (by omega)).1, Nat.div_add_mod, if_pos v, List.getD_eq_getElem _ _ u] at this
  · have p : c.pb y.f.l := by_contra fun p => by rw [if_neg p] at l; omega
    rw [if_pos p] at l
    obtain ⟨x, a, -, b⟩ := k (i - y.f.n) (by omega)
    have := (a.nf ((i - y.f.n) % 2) (by omega)).2 (by rw [a.nums.2.1, p]; rfl) (by omega)
    rw [Nat.div_add_mod, show y.f.n + (i - y.f.n) = i by omega, List.getElem?_eq_getElem u] at this
    rw [Option.some.inj this, b]
def PA (c : Cfg) (ch : Chain) (e : ℕ) (F : FS) : Prop := F.fw.length = 40 ∧ F.N ≤ 2 ^ 14 * c.E ∧ (∀ r ∈ F.recs, ntops r ≤ 342) ∧
  ∀ f, f < e → (ch.file c f).length / 3 / 2 ^ 19 < ntops (F.recs.getD f [])
structure J (c : Cfg) (v : VS) (ch : Chain) : Prop where
  names : ∀ z, v.s.names.contains z → ∃ y ∈ ch.file c z.1, z.2 = some y
  anc : min (ch.len + 1) c.life ≤ v.s.anc.length ∧ ∀ a ∈ v.s.anc, a.2.length = 40
  hd : v.s.anc.head? = some v.s.anc.head!
  files : ∀ e F, v.s.files[e]? = some F → PA c ch e F
  born : ∀ t < ch.len, (ch.born c t).length < 2 ^ 15
  len : ∀ f ∈ ch.forms, (∀ y ∈ f.cms, y.length = 62) ∧ ∀ y ∈ f.nf, y.length = 32
  file : (∀ f, (ch.file c f).length ≤ 2 ^ 14 * c.E) ∧ (ch.file c (c.era ch.len)).length ≤ 2 ^ 14 * (ch.len % c.E)
  pool : 0 ≤ v.m.pool ∧ v.m.pool = ((ch.mints.map (·.v)).sum : ℕ) - (ch.forms.map fun x => x.vbal + (x.fee : ℤ)).sum
  brief : v.R.seals.length ≤ 255 * ch.len ∧ v.R.octets.length ≤ 2 ^ 15 * ch.len ∧ v.R.apps.length ≤ 2 ^ 15 * ch.len
theorem kit_mem (b) : nf.kit b ∈ nf.k0 :: nf.ks := by
  rw [Nets.kit, List.getD_eq_getElem?_getD]
  cases e : (nf.k0 :: nf.ks)[b]?; exacts [.head _, List.mem_of_getElem? e]
theorem grow_le (ok : c.Ok) {a b t} (h : a ≤ 2 ^ 14 * (t % c.E)) (l : b ≤ 2 ^ 14) : a + b ≤ 2 ^ 14 * (t % c.E + 1) ∧ a + b ≤ 2 ^ 14 * c.E := by have := Nat.mod_lt t ok.E; omega
theorem j_step (ok : c.Ok) (ro : Roomy c nf) {v v' ch ys b} (I : Inv c g v.s ch ys) (j : J c v ch) (h : v.step M c nf g b = .ok v') :
    ∃ ch' k, ch.add c b = some ch' ∧ ch'.len = ch.len + 1 ∧ v.s.step c nf.net g b = some (v'.s, k) ∧ Inv c g v'.s ch' (ys ++ k.ys) ∧ J c v' ch' ∧
      v'.m.hh = hc 13 ((c.br ch.len).bd ++ b.take 196) := by
  simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨⟨s', k⟩, h, -, -, m, hm, r, hp, -, -, rfl⟩ := h
  obtain ⟨ch', a1, a2, I', -⟩ := ExecLedger.step_ok ok I h
  obtain ⟨m1, m2, m3, m4⟩ := more_ok _ _ _ _ _ _ _ hm
  refine ⟨ch', k, a1, a2, h, I', ?_, I.len ▸ m1⟩
  have R7 := ro.2 _ (kit_mem k.br)
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨xs, -, h⟩ := B.1 h; obtain ⟨_, ht, h⟩ := B.1 h
  obtain ⟨names, hn, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h; obtain ⟨an, ha, h⟩ := B.1 h; obtain ⟨u, hr, h⟩ := B.1 h
  obtain ⟨fl, hf, h⟩ := B.1 h; obtain ⟨w, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨ls, -, h⟩ := B.1 h
  obtain ⟨⟨tx, mv⟩, hv, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  obtain ⟨rfl, fine⟩ := mines_ok I hz
  have e' := Option.some.inj ((add_of hc hu hv ch I.len.symm).symm.trans a1)
  have ml := mines_len hz
  have pl := proofs_len hp ml.2
  replace ht := (test_eq.1 ht).1
  clear h B hm hp m1 hc hu hv hz
  simp only [I.len, I.ms] at *
  have V := I.valid
  have ft : ∀ f ∈ zs.map (·.f), f.Ok c ∧ f.t = ch.len := List.forall_mem_map.2 fun y m => (fine y m).1
  have bn : ∀ t < ch.len, ch'.born c t = ch.born c t := fun t l => by
    simp only [← e', Chain.born, List.filter_append]
    rw [List.filter_eq_nil_iff (l := ms) |>.2 fun m u => by have := ht m u; simp; omega,
      List.filter_eq_nil_iff (l := zs.map _) |>.2 fun m u => by have := ft m u; simp; omega, List.append_nil, List.append_nil]
  have fi : ∀ f, ch'.file c f = ch.file c f ++ if f = c.era ch.len then (zs.map (·.f)).flatMap (·.filed c) else [] := fun t => by
    simp only [← e', Chain.file, List.filter_append, List.flatMap_append]
    split
    · rw [List.filter_eq_self (l := zs.map _) |>.2 fun m u => by rw [(ft m u).2]; simp; omega]
    · rw [List.filter_eq_nil_iff (l := zs.map _) |>.2 fun m u => by rw [(ft m u).2]; simp; omega]; rfl
  have b0 : (ch'.born c ch.len).length = ((ch.mints.filter (ch.len ≤ ·.t + c.delay) ++ ms).filter (·.t + c.delay = ch.len)).length + (zs.map (·.f.n)).sum := by
    simp only [← e', Chain.born, List.filter_append, List.filter_filter]
    rw [List.filter_eq_nil_iff (l := ch.forms) |>.2 fun m u => by have := (V.each m u).2; simp; omega,
      List.filter_eq_self (l := zs.map _) |>.2 fun m u => by simp [(ft m u).2], List.filter_congr (l := ch.mints) (p := fun a => _ && _) (q := (·.t + c.delay = ch.len)) fun m _ => by
        rw [← Bool.decide_and, decide_eq_decide]; omega, List.nil_append, List.length_append, List.length_map, List.length_flatMap, List.map_map]
    exact congrArg (_ + List.sum ·) (List.map_congr_left fun y m => (fine y m).1.1.len.2.1)
  have nw : ((zs.map (·.f)).flatMap (·.filed c)).length ≤ 2 ^ 14 := by
    rw [List.length_flatMap, List.map_map]
    exact (List.sum_le_sum fun y _ => List.length_take_le _ _).trans (by omega : (zs.map (·.f.n)).sum ≤ _)
  have cu := grow_le ok j.file.2 nw
  rw [← List.length_append, ← if_pos (t := List.flatMap _ _) (e := []) (rfl : c.era ch.len = _), ← fi] at cu
  have old : ∀ e F, v.s.files[e]? = some F → PA c ch' e F := fun e F u => have := (Array.getElem?_eq_some_iff.1 u).1; have := I.files.1
    (j.files e F u).imp_right (.imp_right (.imp_right fun x f b => by rw [fi, if_neg (by omega), List.append_nil]; exact x f b))
  have er : c.era (ch.len + 1) = c.era ch.len + if (ch.len + 1) % c.E = 0 then 1 else 0 := by simp only [Cfg.era, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
  have := ro.1; have := j.brief; have := j.anc.1
  refine ⟨fun z m => ?_, ⟨by rw [a2, List.length_cons, List.length_take]; omega, List.forall_mem_cons.2 ⟨?_, fun a m => j.anc.2 a (List.mem_of_mem_take m)⟩⟩, rfl, ?_, fun t l => ?_,
    e' ▸ List.forall_mem_append.2 ⟨j.len, List.forall_mem_map.2 fun y m => fine_len (fine y m)⟩, ⟨fun f => ?_, ?_⟩, ⟨m4, ?_⟩, by simp only [List.length_append, a2]; omega⟩
  · have m : names.contains z := by
      unfold prune at m; split at m
      exacts [Std.ExtHashSet.contains_of_contains_filter m, m]
    rw [fi]
    rcases file1_sub _ hn z m with m | ⟨x, n, rfl⟩
    · exact (j.names z m).imp fun _ => .imp_left (List.mem_append_left _)
    · obtain ⟨f, a, n⟩ := List.mem_flatMap.1 n
      obtain ⟨p, y, q, e⟩ := slot_filed ok (ft f a).1 x n
      exact ⟨y, List.mem_append_right _ (by rw [if_pos (by rw [p, (ft f a).2])]; exact List.mem_flatMap.2 ⟨f, a, q⟩), e⟩
  · have a := j.anc.2 an (List.mem_of_mem_head? ha)
    rw [grow] at hr
    split at hr
    · cases hr; exact a
    · obtain ⟨_, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 hr; exact fold_len (fun _ _ _ => zc_len) _ e a
  · rw [shut, List.reverse_cons, List.flatten_concat, I.cur, ← if_pos (t := List.flatMap _ _) (e := []) (rfl : c.era ch.len = _), ← fi] at hf
    split at hf
    · refine push_all hf (e := c.era ch.len) (by have := I.files.1; omega) old fun F G u x => ?_
      obtain ⟨_, p, x⟩ := Option.bind_eq_some_iff.1 x
      obtain ⟨_, q, x⟩ := Option.bind_eq_some_iff.1 x
      obtain ⟨x1, x2, x3⟩ := add_eq x
      have r := (rec_any (c.era ch.len) (k := ((ch'.file c (c.era ch.len)).map val).mergeSort) (by rw [List.length_mergeSort, List.length_map]; omega)).1
      have l := (I.files.2 _ _ u).len
      simp only [List.length_mergeSort, List.length_map] at r x3
      refine ⟨x2 ▸ zf2_len q (zc_len p), x3.trans_le cu.2, x1 ▸ List.forall_mem_append.2 ⟨(old _ _ u).2.2.1, List.forall_mem_singleton.2 (by omega)⟩, fun f b => ?_⟩
      rw [x1]
      by_cases d : f = c.era ch.len
      · rw [List.getD_append_right _ _ _ _ (by omega), l, d, Nat.sub_self, List.getD_cons_zero]; omega
      · rw [List.getD_append _ _ _ _ (by omega)]; exact (old _ _ u).2.2.2 f (by omega)
    · cases hf; exact old
  · by_cases d : t = ch.len
    exacts [by rw [d]; omega, by rw [bn t (by omega)]; exact j.born t (by omega)]
  · by_cases d : f = c.era ch.len
    exacts [d ▸ cu.2, by rw [fi, if_neg d, List.append_nil]; exact j.file.1 f]
  · rw [a2, er]
    split
    · have := I'.cur
      rw [if_pos ‹_›, a2, er, if_pos ‹_›] at this
      rw [← this]; exact Nat.zero_le _
    · rw [show (ch.len + 1) % c.E = ch.len % c.E + 1 by
        have a := Nat.div_add_mod (ch.len + 1) c.E; have := Nat.div_add_mod ch.len c.E
        rw [show (ch.len + 1) / c.E = ch.len / c.E from er.trans (by rw [if_neg ‹_›]; rfl)] at a; omega]
      exact cu.1
  · have : (zs.zip xs.1).map (fun z => z.1.f.vbal + (z.1.f.fee : ℤ)) = (zs.map (·.f)).map fun x => x.vbal + (x.fee : ℤ) := by
      conv_rhs => rw [← List.map_fst_zip ml.1, List.map_map, List.map_map]
      rfl
    rw [m2, j.pool.2, this, ← e']
    simp only [List.map_append, List.sum_append, Nat.cast_add]; ring
end ByteValidator.LedgerBytes
