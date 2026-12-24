import TowerProofs.TreeProgramWords
import TowerProofs.TreePrograms
/-! Top.Sem in the words of the format registry: Regy.Client. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TowerProofs.SlotProgramsModel
open TowerProofs.BlakeCipher Leaf
def dg (a b : Q) : Dg := cvD (d2 a b)
def toD : List Q → List Dg
  | a :: b :: l => dg a b :: toD l
  | _ => []
def φD (y : Dg) : F2 := φ (q2 y.a y.b, q2 y.c y.d)
theorem φD_dg (a b) : φD (dg a b) = φ (a, b) := by simp only [φD, dg, cvD, d2, q2_eta]
theorem φD_inj : Function.Injective φD := fun x y h => by
  have a := congrArg (·.re) h; have b := congrArg (·.im) h
  ext1
  exacts [(lo_q2 ..).symm.trans ((congrArg (BitVec.extractLsb' 0 64) a).trans (lo_q2 ..)), (hi_q2 ..).symm.trans ((congrArg (BitVec.extractLsb' 64 64) a).trans (hi_q2 ..)),
    (lo_q2 ..).symm.trans ((congrArg (BitVec.extractLsb' 0 64) b).trans (lo_q2 ..)), (hi_q2 ..).symm.trans ((congrArg (BitVec.extractLsb' 64 64) b).trans (hi_q2 ..))]
theorem toD_ok : ∀ n (l : List Q), l.length = 2 * n → flat (toD l) = fl l ∧ (toD l).length = n ∧ ∀ r, toD (l ++ r) = toD l ++ toD r
  | 0, [], _ => ⟨rfl, rfl, fun _ => rfl⟩
  | n + 1, a :: b :: l, h => have ⟨x, y, z⟩ := toD_ok n l (by simp at h; omega); ⟨congrArg (fl [a, b] ++ ·) x, congrArg (· + 1) y, fun r => congrArg (dg a b :: ·) (z r)⟩
theorem bit_fl : ∀ (b : List Q) i, (TowerProofs.gd (fl b) (i / 64)).getLsbD (i % 64) = (b.getD (i / 128) 0).bit (i % 128)
  | [], i => by show (0#64).getLsbD _ = (0#128).getLsbD _; simp
  | x :: b, i => by
    by_cases h : i < 128
    · rw [show i / 128 = 0 by omega, show i % 128 = i by omega, List.getD_cons_zero]; conv_rhs => rw [← q2_eta x, bit_q2]
      split
      · rw [show i / 64 = 0 by omega, show i % 64 = i by omega]; rfl
      · rw [show i / 64 = 1 by omega, show i % 64 = i - 64 by omega]; rfl
    · have := bit_fl b (i - 128)
      rw [show i / 128 = (i - 128) / 128 + 1 by omega, show i / 64 = (i - 128) / 64 + 2 by omega, show i % 128 = (i - 128) % 128 by omega, show i % 64 = (i - 128) % 64 by omega]; exact this
def items (w : Nat) : Nat → List Q → List Dg
  | 0, _ => []
  | n + 1, s => dg (h0 s) (h0 s.tail) :: items w n (s.drop w)
theorem items_len (w) : ∀ n s, (items w n s).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (items_len w n _)
theorem items2 : ∀ n (l : List Q), l.length = 2 * n → items 2 n l = toD l
  | 0, [], _ => rfl
  | n + 1, a :: b :: l, h => congrArg (dg a b :: ·) (items2 n l (by simp at h; omega))
theorem items4 : ∀ n (s : List Q), s.length = n * 4 → toD s = pairs ((items 4 n s).zip (items 4 n (s.drop 2))) ∧ fl (pick 4 2 n s) = flat (items 4 n s)
  | 0, [], _ => ⟨rfl, rfl⟩
  | n + 1, a :: b :: c :: d :: l, h => have ⟨x, y⟩ := items4 n l (by simp at h; omega); ⟨congrArg (dg a b :: dg c d :: ·) x, congrArg (fl [a, b] ++ ·) y⟩
  | n + 1, [], h | n + 1, [_], h | n + 1, [_, _], h | n + 1, [_, _, _], h => by simp at h; try omega
theorem items6 : ∀ n (s : List Q), s.length = n * 6 → toD s = trips ((items 6 n s).zip ((items 6 n (s.drop 2)).zip (items 6 n (s.drop 4)))) ∧
    fl (pick 6 2 n (s.drop 2)) = flat (items 6 n (s.drop 2)) ∧ fl (pick 6 2 n s) = flat (items 6 n s) ∧ toD (pick 6 2 n s) = items 6 n s
  | 0, [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, a :: b :: c :: d :: e :: f :: l, h => have ⟨x, y, z, u⟩ := items6 n l (by simp at h; omega)
    ⟨congrArg (dg a b :: dg c d :: dg e f :: ·) x, congrArg (fl [c, d] ++ ·) y, congrArg (fl [a, b] ++ ·) z, congrArg (dg a b :: ·) u⟩
  | n + 1, [], h | n + 1, [_], h | n + 1, [_, _], h | n + 1, [_, _, _], h | n + 1, [_, _, _, _], h | n + 1, [_, _, _, _, _], h => by simp at h; try omega
theorem sel_hot {α} {b : Nat → TowerField.K} : ∀ (l : List α) o i x, l[i]? = some x → (∀ j < l.length, (b ((o + j) / 64)).getLsbD ((o + j) % 64) = decide (j = i)) → sel b o l = [x]
  | y :: l, o, 0, x, e, h => by
    have : ∀ (l : List α) o, (∀ j < l.length, (b ((o + j) / 64)).getLsbD ((o + j) % 64) = false) → sel b o l = [] := fun l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons y l ih => exact fun o h => by rw [sel, if_neg (by simpa using h 0 (by simp)), ih _ fun j c => by rw [Nat.add_right_comm]; exact h (j + 1) (by simpa using c)]
    cases e; rw [sel, if_pos (by simpa using h 0 (by simp)), this _ _ fun j c => by rw [Nat.add_right_comm]; simpa [Nat.add_assoc] using h (j + 1) (by simpa using c)]
  | y :: l, o, i + 1, x, e, h => by
    rw [sel, if_neg (by simpa using h 0 (by simp)), sel_hot l _ i x e fun j c => by rw [Nat.add_right_comm]; simpa [Nat.add_assoc] using h (j + 1) (by simpa using c)]
variable {B : Rows.In × Rows.Out → Prop} {ϖ : Par} {π : BlakeCipher.Par} {n0 : Nat} {N : NF π n0} {R : Regy N.X} {c : Cfg} {ψ : F2 →+* c.F} (hφ : ∀ a b, c.φ (dg a b) = ψ (φ (a, b)))
  {Is : String → List TowerField.K → Dg → Prop} (hI : ∀ r w a b, Dig B r w [a, b] → Is (c.nm r) (fl w) (dg a b)) {Kd : N.X → List Dg → Prop} {Lf : Dg → Prop}
/-- the child verifier k serves the formats chs; acceptance by its tree is Kd (the bridge to the registered verifier) -/
def Kof (B : Rows.In × Rows.Out → Prop) (ϖ : Par) (Kd : N.X → List Dg → Prop) (chs : List N.X) (rk : Nat) (k : Kid) (z : Bool := false) : Prop := k.fds.map (fun q => d2 q.1 q.2) = chs.map N.fd ∧ k.rank = rk ∧ k.fds.length ≤ 128 ∧
  ∀ fd par f S b, Sel k fd par → N.fd f = d2 fd.1 fd.2 → Ex B N f (iop ϖ.VT ϖ.tv k.ns k.body (par.drop 1).toArray 0 []) (N.fd f) [] 0 [] [] (S, b) → (z → lo32 (S.getD 2 0) < lo32 (ϖ.x 3)) → Kd f (toD (if z then S.eraseIdx 2 else S))
/-- the value under the commitment -/
def ψQ (kw : List Dg) (m : Nat → TowerField.K) : Dg := let w := (List.range 7).map fun i => q2 (m (2 * i)) (m (2 * i + 1)); dg (sv (toQ (flat kw)) (w.drop 2) w 0) (sv (toQ (flat kw)) (w.drop 2) w 1)
def Mt (c : Cfg) (B : Rows.In × Rows.Out → Prop) (ϖ : Par) (R : Regy N.X) (Kd : N.X → List Dg → Prop) : Kind N.X → Top → Prop
  | .m ch, .m k => Kof B ϖ Kd [ch] (R.rank ch) k ∧ ∃ n, k.ns = 2 * n
  | .x ch, .x k n => Kof B ϖ Kd [ch] (R.rank ch) k ∧ n = R.nc ch ∧ k.ns = 2 * n
  | .s n, .s 1 ns n' | .S n, .S 1 ns n' => ns = 2 * n ∧ n' = n
  | .y t rk n chs, .y k n' 0 0 false none s => Kof B ϖ Kd chs rk k ∧ n' = n ∧ s = t ∧ k.ns = 2 + n * 4
  | .z ch, .y k n 2 0 true none false => Kof B ϖ Kd [ch] (R.rank ch) k ∧ n = R.nc ch ∧ k.ns = 2 + n * 6
  | .j t ch ch2, .y k n 2 0 false (some k2) s => Kof B ϖ Kd [ch] (R.rank ch) k ∧ Kof B ϖ Kd [ch2] (R.rank ch2) k2 ∧ n = R.nc ch ∧ s = t ∧ k.ns = 2 + n * 6
  | .v ch, .v k n => Kof B ϖ Kd [ch] (R.rank ch) k ∧ n = R.nc ch ∧ k.ns = 2 + n * 4 ∧ c.ψ = some ψQ
  | .C ch, .C k => Kof B ϖ Kd [ch] (R.rank ch) k ∧ ∃ n, k.ns = 2 * n
  | .B ch, .H k _ false => Kof B ϖ Kd [ch, ch] (R.rank ch) k
  | .H ch sf fd, .H k _ true => Kof B ϖ Kd [ch, sf] (R.rank ch) k true ∧ fd = cvD (N.fd sf)
  | _, _ => False
def own (x : Nat → Q) : Kind N.X → List Dg
  | .m _ => [dg (x 1) (x 2)]
  | .s _ | .S _ | .z _ => [dg (x 3) (x 4), dg (x 5) (x 6), dg (x 7) (x 8)]
  | .C _ => [dg (x 1) (x 2), dg (x 3) (x 4)]
  | .B _ | .H .. => [dg (x 4) (x 5), dg (x 6) (x 7)]
  | .v _ => toD ((List.range' 3 12).map x)
  | _ => [dg (x 3) (x 4), dg (x 5) (x 6)]
theorem acc_kid {chs rk k par S z} (K : Kof B ϖ Kd chs rk k z) (a : Acc B ϖ N k par S) (d : z → lo32 (S.getD 2 0) < lo32 (ϖ.x 3) := by nofun) :
    ∃ ch, live (TowerProofs.gd (fl (par.take 1))) chs = [ch] ∧ Kd ch (toD (if z then S.eraseIdx 2 else S)) := by
  obtain ⟨fd, f, b, s, e, x⟩ := a
  refine ⟨f, ?_, K.2.2.2 _ _ _ _ _ s e x d⟩
  have l : k.fds.length = chs.length := by simpa using congrArg List.length K.1
  have g : ∀ i : Nat, k.fds[i]? = some fd → chs[i]? = some f := fun i h => by
    have := congrArg (·[i]?) K.1
    simp only [List.getElem?_map, h, Option.map_some, ← e] at this
    obtain ⟨y, u, v⟩ := Option.map_eq_some_iff.1 this.symm; rw [u, N.fd_inj v]
  unfold live; split
  · next o =>
    obtain ⟨i, h⟩ : ∃ i : Nat, k.fds[i]? = some fd := s.elim (fun x => ⟨0, by simp [x.1]⟩) fun ⟨_, _, i, x, _⟩ => ⟨i, x⟩
    match chs, o, List.mem_of_getElem? (g i h) with | [_], _, m => rw [List.mem_singleton.1 m]
  · next o =>
    obtain ⟨-, w, i, h, rfl, t⟩ := s.resolve_left fun x => o (by rw [← l, x.1]; rfl)
    have := K.2.2.1
    exact sel_hot _ _ i _ (g i h) fun j m => by rw [bit_fl, ← t j (l ▸ m), Nat.zero_add, show j / 128 = 0 by omega, show j % 128 = j by omega]; rfl
theorem acc_one {ch rk k par S} (K : Kof B ϖ Kd [ch] rk k) (a : Acc B ϖ N k par S) : Kd ch (toD S) := by
  obtain ⟨f, e, x⟩ := acc_kid K a; cases e; exact x
theorem live2 {α} {w : Q} {a b c : α} (h : live (TowerProofs.gd (fl [w])) [a, b] = [c]) : c = if w.bit 1 then b else a := by
  have u := bit_fl [w] 0; have v := bit_fl [w] 1
  simp only [live, List.length_cons, List.length_nil, Nat.reduceAdd, OfNat.ofNat_ne_one, if_false, sel, Nat.zero_add, u, v] at h
  change (if w.bit 0 then _ :: (if w.bit 1 then _ else _) else if w.bit 1 then _ else _) = _ at h
  revert h; cases w.bit 0 <;> cases w.bit 1 <;> simp [eq_comm]
theorem jq_ok : ∀ n s b e, JQ n s b e → Regy.Joins (dg b.1 b.2) ((items 4 n s).zip (items 4 n (s.drop 2))) (dg e.1 e.2)
  | 0, _, _, _, h => h ▸ .nil
  | n + 1, s, b, e, h => by
    rw [items, items, List.zip_cons_cons, show (s.drop 2).drop 4 = (s.drop 4).drop 2 by simp]
    rcases h with h | ⟨rfl, h⟩; exacts [.skip (jq_ok n _ _ _ h), .take (jq_ok n _ _ _ h)]
theorem hist {n} {S : List Q} {x : Nat → Q} (l : S.length = 4 * (n + 1)) (t : S.take 2 = [x 4, x 5]) (j : JQ n (S.drop 4) (h0 (S.drop 2), h0 (S.drop 2).tail) (x 6, x 7)) :
    ∃ y r, toD S = pairs (y :: r) ∧ Regy.Joins y.2 r (dg (x 6) (x 7)) ∧ y.1 = dg (x 4) (x 5) := by
  match S, l, t with
  | _ :: _ :: _ :: _ :: S, l, rfl => exact ⟨(_, _), _, (items4 (n + 1) _ (by omega)).1, jq_ok n _ _ _ j, rfl⟩
  | [], l, _ | [_], l, _ | [_, _], l, _ | [_, _, _], l, _ => simp at l; try omega
include hφ
theorem fpv_sel {bw b} (hb : ∀ i, (TowerProofs.gd bw (i / 64)).getLsbD (i % 64) = (List.getD b (i / 128) 0 : Q).bit (i % 128)) (w g) : ∀ n i s,
    ψ (fpv true w g b n i s) = ((sel (TowerProofs.gd bw) i (items w n s)).map fun y => ψ (φ g) + c.φ y).prod
  | 0, _, _ => map_one ψ
  | n + 1, i, s => by rw [fpv, map_mul, fpv_sel hb w g n, items, sel, hb]; cases (b.getD (i / 128) 0).bit (i % 128) <;> simp [hφ]
include hI
theorem cut_cl {n S a b o} (l : S.length = 2 * n) (h : Cut B ϖ n S [a, b] o) : Regy.CutP c Is (dg (ϖ.x 1) (ϖ.x 2)) (dg a b) (toD S) (dg (ϖ.x o) (ϖ.x (o + 1))) (dg (ϖ.x (o + 2)) (ϖ.x (o + 3))) := by
  obtain ⟨t, -, x, y⟩ := h
  exact ⟨fl t, hI _ _ _ _ x, by rw [hφ, y, fpv_sel hφ (bit_fl t), items2 _ _ l, Cfg.fp, hφ]⟩
theorem fold_cl {rk n w s t} {chs : List N.X} {ch par b d0 d1 p0 p1} (lv : live (TowerProofs.gd (fl (List.take 1 par))) chs = [ch]) (lb : b.length = if n = 1 then 0 else (n + 127) / 128) (e : fl (pick w 2 n s) = flat (items w n s))
    (x : Dig B (256 + rk) (b ++ List.replicate (b.length % 2) 0 ++ pick w 2 n s ++ par.take 1) [d0, d1]) (y : φ (p0, p1) = fpv (n ≠ 1) w (0, 0) b n 0 t) :
    Regy.Fold c Is rk chs ch ((items w n s).zip (items w n t)) (dg d0 d1) (dg p0 p1) := by
  have z : ψ (φ (0, 0)) = 0 := map_zero ψ
  refine ⟨fl (b ++ List.replicate (b.length % 2) 0), _, by simp only [fl_len, hb, List.length_zip, items_len, Nat.min_self, List.length_append, List.length_replicate, lb]; split <;> omega, lv, ?_, ?_⟩
  · rw [List.map_fst_zip (by simp [items_len]), ← e, ← fl_append, ← fl_append]; exact hI _ _ _ _ x
  · rw [show (fun x : Dg × Dg => c.φ x.2) = c.φ ∘ Prod.snd from rfl, ← List.map_map, ← live_map, List.map_snd_zip (by simp [items_len]), hφ, y, live, items_len]
    split
    · next q => subst q; simp [fpv, items, hφ, z]
    · next q =>
      rw [decide_eq_true q, fpv_sel hφ (bw := fl (b ++ List.replicate (b.length % 2) 0)) (fun i => (bit_fl _ i).trans ?_), z]; simp
      congr 1; simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]; split
      · rfl
      · rw [List.getElem?_eq_none (by omega)]; split <;> rfl
omit hφ in
theorem fin_cl {t : Bool} {a b o} (h : if t then ∃ s : List Q, s.length = 2 ∧ Dig B 512 ([a, b] ++ s) (pb ϖ o) else [a, b] = pb ϖ o) : Regy.fin c Is t (dg a b) (dg (ϖ.x o) (ϖ.x (o + 1))) := by
  cases t
  · cases h; rfl
  · obtain ⟨s, -, x⟩ := h; exact ⟨fl s, hI _ _ _ _ x⟩
theorem sem_client {k t} (m : Mt c B ϖ R Kd k t) (s : t.Sem B ϖ N) : R.Client c Is Kd Lf (dg (ϖ.x 1) (ϖ.x 2)) (own ϖ.x k) k := by
  have two : ∀ {r w d}, Dig B r w d → ∃ a b, d = [a, b] := fun h => List.length_eq_two.1 h.1
  unfold Mt at m; split at m
  · obtain ⟨K, n, e⟩ := m; obtain ⟨par, S, l, a, d⟩ := s
    exact ⟨_, _, acc_one K a, by rw [(toD_ok n S (l.trans e)).1, ← K.2.1]; exact hI _ _ _ _ d, rfl⟩
  · obtain ⟨K, rfl, e⟩ := m; obtain ⟨par, S, d, l, a, x, y⟩ := s; obtain ⟨u, v, rfl⟩ := two x
    exact ⟨_, _, _, _, acc_one K a, (toD_ok _ S (l.trans e)).2.1, by rw [(toD_ok _ S (l.trans e)).1, ← K.2.1]; exact hI _ _ _ _ x, cut_cl hφ hI (l.trans e) y, rfl⟩
  · obtain ⟨rfl, rfl⟩ := m; obtain ⟨S, l, x, y⟩ := s
    exact ⟨_, _, _, _, (toD_ok _ S l).2.1, (toD_ok _ S l).1 ▸ hI _ _ _ _ x, cut_cl hφ hI l y, rfl⟩
  · next n _ _ =>
    obtain ⟨rfl, rfl⟩ := m; obtain ⟨L, e, l, a, le, x, y⟩ := s; obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 le
    have : ∀ {n} (L : List (List Q × List Q)), (∀ x ∈ L, x.1.length = 2 * n ∧ Dig B 1 x.1 x.2) → ∃ M : List (List Dg × Dg), M.length = L.length ∧ (∀ x ∈ M, x.1.length = n ∧ Is (c.nm 1) (flat x.1) x.2) ∧
        flat (M.map (·.2)) = fl (L.flatMap (·.2)) ∧ (M.map (·.1)).flatten = toD (L.flatMap (·.1.take (2 * n))) ∧ (L.flatMap (·.1.take (2 * n))).length = 2 * (L.length * n) := fun {n} L => by
      induction L with
      | nil => exact fun _ => ⟨[], rfl, nofun, rfl, rfl, by simp⟩
      | cons x L ih =>
        intro h; obtain ⟨⟨l, d⟩, h⟩ := List.forall_mem_cons.1 h; obtain ⟨M, a, b, c, e, f⟩ := ih h; obtain ⟨t, z⟩ := x; obtain ⟨u, v, rfl⟩ := two d
        simp only [List.flatMap_cons, List.take_of_length_le l.le, (toD_ok n t l).2.2, List.length_append, List.length_cons, f, l]
        exact ⟨(toD t, dg u v) :: M, by simp [a], List.forall_mem_cons.2 ⟨⟨(toD_ok n t l).2.1, (toD_ok n t l).1 ▸ hI _ _ _ _ d⟩, b⟩, congrArg (fl [u, v] ++ ·) c, congrArg (toD t ++ ·) e, by ring⟩
    obtain ⟨M, m1, m2, m3, m4, m5⟩ := this L a
    refine ⟨M, dg u v, _, _, _, m1.trans l, m2, ?_, m4 ▸ cut_cl hφ hI (l ▸ m5) y, rfl⟩
    have := hI _ _ _ _ x; rw [fl_append, ← m3] at this; rw [flat, List.flatMap_append]; exact this
  · obtain ⟨K, rfl, rfl, e⟩ := m; obtain ⟨par, S, b, d, l, a, lb, -, -, x, y, z⟩ := s; obtain ⟨u, v, rfl⟩ := two x
    obtain ⟨ch, lv, a⟩ := acc_kid K a; have i := items4 _ S (l.trans (e ▸ Nat.add_sub_cancel_left ..))
    exact ⟨ch, _, _, _, _, i.1 ▸ (show Kd _ (_ :: toD S) from a), by simp [items_len], fold_cl hφ hI lv lb i.2 (K.2.1 ▸ x) z, fin_cl hI y, rfl⟩
  · obtain ⟨K, rfl, e⟩ := m; obtain ⟨par, S, b, d, l, a, lb, q, -, x, rfl, z⟩ := s; have i := items6 _ S (l.trans (e ▸ Nat.add_sub_cancel_left ..))
    refine ⟨_, _, _, _, i.1 ▸ (show Kd _ (_ :: toD S) from acc_one K a), by simp [items_len], ?_, ?_, rfl⟩
    · rw [List.map_fst_zip (by simp [items_len]), ← i.2.2.1, ← K.2.1]; exact hI _ _ _ _ (q rfl)
    · rw [List.map_snd_zip (by simp [items_len])]; exact fold_cl hφ hI rfl lb i.2.1 (K.2.1 ▸ x) z
  · obtain ⟨K, K2, rfl, rfl, e⟩ := m; obtain ⟨par, S, b, d, l, a, lb, -, q, x, y, z⟩ := s; obtain ⟨u, v, rfl⟩ := two x; have i := items6 _ S (l.trans (e ▸ Nat.add_sub_cancel_left ..)); obtain ⟨_, q⟩ := q _ rfl
    refine ⟨_, _, _, _, i.1 ▸ (show Kd _ (_ :: toD S) from acc_one K a), ?_, by simp [items_len], ?_, fin_cl hI y, rfl⟩
    · rw [List.map_fst_zip (by simp [items_len]), ← i.2.2.2]; exact acc_one K2 q
    · rw [List.map_snd_zip (by simp [items_len])]; exact fold_cl hφ hI rfl lb i.2.1 (K.2.1 ▸ x) z
  · obtain ⟨K, rfl, e, q⟩ := m; obtain ⟨par, S, b, d, t, l, a, lb, x, lt, y, z⟩ := s; obtain ⟨u, v, rfl⟩ := two x; have i := items4 _ S (l.trans (e ▸ Nat.add_sub_cancel_left ..))
    refine ⟨_, _, _, _, toD ((List.range' 7 8).map ϖ.x), _, _, i.1 ▸ (show Kd _ (_ :: toD S) from acc_one K a), by simp [items_len], fold_cl hφ hI rfl lb i.2 (K.2.1 ▸ x) z, q, rfl, hI _ _ _ _ y, ?_, rfl⟩
    have w : ∀ l : List Q, l.length = 7 → (List.range 7).map (fun i => q2 (TowerProofs.gd (fl l) (2 * i)) (TowerProofs.gd (fl l) (2 * i + 1))) = l := fun l h => by
      match l, h with | [a, b, c, d, e, f, g], _ => conv_rhs => rw [← q2_eta a, ← q2_eta b, ← q2_eta c, ← q2_eta d, ← q2_eta e, ← q2_eta f, ← q2_eta g]
                                                    rfl
    rw [ψQ, w _ (by simp [lt]), (toD_ok 4 _ rfl).1, ← List.append_nil (fl _), toQ_fl, show toQ [] = [] from rfl, List.append_nil]
    have r : ∀ (x k : Q) ps, x = dotV (dotV (x + k + 0) ps + k + 0) ps := fun x k ps => by
      rw [add_assoc, dotV_add, add_assoc, dotV_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact congrArg₂ dg (r ..) (r ..)
  · obtain ⟨K, n, e⟩ := m; obtain ⟨par, S, d, p, q, t, l, a, x, y, z⟩ := s; obtain ⟨u, v, rfl⟩ := two x; obtain ⟨u', v', rfl⟩ := two y
    exact ⟨_, dg u v, dg p q, dg u' v', dg (ϖ.x 1) (ϖ.x 2), _, acc_one K a, by rw [(toD_ok n S (l.trans e)).1, ← K.2.1]; exact hI _ _ _ _ x, hI _ _ _ _ y, hI _ _ _ _ z, rfl⟩
  · obtain ⟨w, e, S, l, t, j, -, a⟩ := s; obtain ⟨y, r, u, v, x⟩ := hist l t j; obtain ⟨c, p, q⟩ := acc_kid m (a nofun).choose_spec
    exact ⟨y, r, _, by rw [← u, ← (live2 p).trans (ite_self _)]; exact q, v, x ▸ rfl⟩
  · obtain ⟨K, rfl⟩ := m; obtain ⟨w, e, S, l, t, j, d, a⟩ := s; obtain ⟨y, r, u, v, x⟩ := hist l t j
    have k := fun h => acc_kid K (a h).choose_spec d
    refine ⟨y, r, _, ?_, v, x ▸ rfl⟩
    rw [← u]; cases b : w.bit 1
    · obtain ⟨c, p, q⟩ := k fun _ h => by rw [b] at h; cases h
      have := live2 p; rw [b] at this; cases this; exact .inl q
    · refine .inr fun g => ?_
      obtain ⟨c, p, q⟩ := k fun _ _ => by
        have := congrArg (·[1]?) K.1; simp only [List.getElem?_map] at this
        obtain ⟨z, z1, z2⟩ := Option.map_eq_some_iff.1 this
        have := (φD_dg ..).symm.trans ((congrArg φD (g.trans (congrArg cvD z2.symm))).trans (φD_dg z.1 z.2))
        rw [z1]; exact congrArg some (Prod.ext (congrArg (·.re) this).symm (congrArg (·.im) this).symm)
      have := live2 p; rw [b] at this; cases this; exact q
  · cases m
#print axioms sem_client
end TowerProofs.SlotProgramsModel
