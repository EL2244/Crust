import NextBlock.Code.CloserLevels
import NextBlock.Proofs.SwitchTableFit
/-! Encoder, trees, folds; parts that end the seal. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator
open SealLevels PP _root_.Seal
section
variable {α β α' β' : Type}
theorem Fits.fin {K} {f : α → α'} {e} {p : PP β} {Us σ d} (h : Fits (fun a => K (f a)) e p Us σ d) : Fits K (e.bind fun a => .pure (f a)) p Us σ d := by
  induction h with
  | pure h => exact .pure h
  | send a b _ ih => exact .send a b ih
  | round a b _ ih => exact .round a b ih
  | root a b c _ ih => exact .root a b c ih
  | cols a b c _ ih => exact .cols a b c ih
def FA (Us : List Tb) (e : XP α) (p : PP β) (n : ℕ) (good : α → β → Prop) : Prop :=
  ∀ K σ d, σ ≤ 1 → n ≤ d → (∀ a b σ' d', good a b → σ' ≤ 1 → d ≤ d' + n → K a b Us σ' d') → Fits K e p Us σ d
theorem Ft.fa {good} {e : XP α} {p : PP β} {n Us} (h : Ft good e p n) : FA Us e p n good := fun _ => h.fits
def Fz (Z : α → List Tb → Prop) (Us : List Tb) (σ : ℕ) (e : XP α) (p : PP β) (n : ℕ) : Prop := ∀ d K, n ≤ d → (∀ a b Us' d', Z a Us' → K a b Us' 0 d') → Fits K e p Us σ d
variable {Z : α → List Tb → Prop} {Us : List Tb} {σ n m : ℕ} {e : XP α} {p : PP β}
theorem Fz.pure {a : α} {b : β} (h : Z a Us) : Fz Z Us 0 (.pure a) (.pure b) n := fun _ _ _ k => .pure (k _ _ _ _ h)
theorem Fz.le (h : Fz Z Us σ e p n) (l : n ≤ m) : Fz Z Us σ e p m := fun d K u => h d K (l.trans u)
theorem Fz.bind {Z good} {f : α → XP α'} {g : β → PP β'} (h : FA Us e p n good) (s : σ ≤ 1) (t : ∀ a b σ', good a b → σ' ≤ 1 → Fz Z Us σ' (f a) (g b) m) :
    Fz Z Us σ (e.bind f) (p.bind g) (n + m) := fun d K u k => .bind (h _ σ d s (by omega) fun a b σ' d' x y z => t a b σ' x y d' K (by omega) k)
theorem Fz.fin {Z : α' → List Tb → Prop} (f : α → α') (h : Fz (fun a => Z (f a)) Us σ e p n) : Fz Z Us σ (e.bind fun a => .pure (f a)) p n :=
  fun d _ u k => .fin (h d _ u fun a => k (f a))
theorem Fz.test {c : Bool} {k} (x : c) (h : Fz Z Us σ (k ()) p n) : Fz Z Us σ (XP.test c k) p n := by rwa [XP.test, if_pos x]
theorem Fz.sendS {c k} {k' : Unit → PP β} {s : Str} (w : List F) (x : w.length = m) (y : s ++ zero c = w.flatMap F.bytes) (h : Fz Z Us (max σ 1) (k w.toArray) (k' ()) n) :
    Fz Z Us σ (.send m c k) (.send s k') (m + n) := fun d K u v => by
  subst x
  refine .send (by omega) (by simpa [List.length_flatMap, Nat.mul_comm] using congrArg List.length y) ?_
  rw [y, ← List.append_nil (w.flatMap _), show wl _ (_ ++ []) = w from XP.wl_bytes w]
  exact h _ K (by omega) v
theorem Fz.send {k} {k' : Unit → PP β} {w : V} (x : w.size = m) (h : Fz Z Us (max σ 1) (k w) (k' ()) n) : Fz Z Us σ (.send m 0 k) (.say w k') (m + n) :=
  .sendS w.toList x (List.append_nil _) h
theorem Fz.round {b f0 f1 k} {k' : V → PP β} (l : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m) (h : ∀ c : V, c.size = m → offSub c f0 f1 → Fz Z Us 0 (k c) (k' c) n) :
    Fz Z Us σ (.round b m f0 f1 k) (.round k') (16 + n) := fun d K u v => .round (by omega) l fun c x y => h c x y _ K (by omega) v
theorem Fz.root {l lN k} {k' : Unit → PP β} {t : Tb} (x : t.l = l) (s : σ ≤ 1) (o : t.Ok) (h : Fz Z (Us ++ [t]) 2 (k ()) (k' ()) n) : Fz Z Us σ (.root l lN k) (.root t k') (32 + n) :=
  fun d K u v => x ▸ .root (by omega) s o (h _ K (by omega) v)
theorem Fz.cols {j l nb N qs k} {t : Tb} (x : Us[j]? = some t) (y : t.l = l ∧ t.nb = nb ∧ t.N = N ∧ ∀ q ∈ qs, q < N) (h : Fz Z Us σ (k (qs.map t.tr.at)) p n) :
    Fz Z Us σ (.cols j l nb N qs k) p (116 * qs.length + n) := fun d K u v => by
  obtain ⟨rfl, rfl, rfl, y⟩ := y
  exact .cols (by omega) x y (h _ K (by omega) v)
end
namespace SealLevels
theorem tab_congr {α : Type} {n} {f g : ℕ → α} (h : ∀ i < n, f i = g i) : tab n f = tab n g := congrArg Array.ofFn (_root_.funext fun i : Fin n => h i i.2)
theorem pad_get {n i} (a : V) (h : i < n) : (PP.pad n a)[i]! = a[i]! := (tab_get _ h).trans (by split; exacts [rfl, (get_ge (not_lt.1 ‹_›)).symm])
theorem eval_half {n c i} (a : ℕ → F) (l : 2 ^ n * (c + 1) ≤ 2 ^ 32) (u : i < 2 ^ n) :
    (nv (2 ^ (n + 1)) a).eval (om (2 ^ n * c + i)) = (nv (2 ^ n) fun I => a I + om c * a (2 ^ n + I)).eval (om (2 ^ n * c + i)) := by
  rw [pow_succ', nv_two, eval_add, eval_mul, eval_map_algebraMap, ← sb_eq, om_sb (by rw [Nat.mul_succ] at l; omega), Nat.shiftRight_eq_div_pow, div_of u]
  simp only [eval_nv, mul_sum, ← sum_add_distrib, add_mul, mul_assoc]
theorem om_odd (c) : om (2 * c + 1) = om (2 * c) + 1 := by
  rw [← Nat.xor_one_of_even (even_two_mul c), om_xor]; simp [om, span, sum_eq, sum_range_succ', cb0, Nat.testBit_succ]
theorem halves {n c} (l : 2 ^ (n + 1) * (c + 1) ≤ 2 ^ 32) : (2 ^ n * (2 * c + 1) ≤ 2 ^ 32 ∧ 2 ^ n * (2 * c + 1 + 1) ≤ 2 ^ 32) ∧ ∀ i, 2 ^ (n + 1) * c + i = 2 ^ n * (2 * c) + i ∧
    2 ^ (n + 1) * c + (2 ^ n + i) = 2 ^ n * (2 * c + 1) + i :=
  have : 2 ^ n * (2 * c + 1 + 1) ≤ 2 ^ 32 := le_trans (le_of_eq (by ring)) l
  ⟨⟨(Nat.mul_le_mul_left _ (Nat.le_succ _)).trans this, this⟩, fun _ => ⟨by ring, by ring⟩⟩
theorem lt_mul {B n i r : ℕ} (a : i < n) (b : r < B) : B * i + r < B * n := by have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt a); rw [Nat.mul_succ] at this; omega
theorem fft_ok (B) : ∀ n c (a : V), a.size = B * 2 ^ n → 2 ^ n * (c + 1) ≤ 2 ^ 32 → (fft B n c a).size = B * 2 ^ n ∧
    ∀ i < 2 ^ n, ∀ r < B, (fft B n c a)[B * i + r]! = (nv (2 ^ n) fun I => a[B * I + r]!).eval (om (2 ^ n * c + i))
  | 0, _, _, s, _ => ⟨s, fun i u r _ => by simp [show i = 0 by omega, eval_nv, Xp, fft]⟩
  | n + 1, c, a, s, l => by
    obtain ⟨⟨l1, l2⟩, e⟩ := halves l
    have x := fun f => fft_ok B n (2 * c) (tab _ f) (tab_size _ _) l1
    have y := fun f => fft_ok B n (2 * c + 1) (tab _ f) (tab_size _ _) l2
    rw [fft]
    refine ⟨by rw [Array.size_append, (x _).1, (y _).1]; ring, fun i u r v => ?_⟩
    by_cases z : i < 2 ^ n
    · rw [app_l _ ((lt_mul z v).trans_eq (x _).1.symm), (x _).2 i z r v, (e i).1, eval_half _ l1 z]
      exact congrArg _ (nv_congr fun I w => by rw [tab_get _ (lt_mul w v), Nat.mul_add, Nat.add_assoc])
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 z)
      rw [app_r _ (B * i + r) (by rw [(x _).1]; ring), (y _).2 i (by omega) r v, (e i).2, eval_half _ l2 (by omega)]
      exact congrArg _ (nv_congr fun I w => by rw [tab_get _ (lt_mul w v), tab_get _ (lt_mul w v), om_odd, Nat.mul_add, Nat.add_assoc]; ring)
theorem ifft_ok : ∀ n c (y : V) (a : ℕ → F), 2 ^ n * (c + 1) ≤ 2 ^ 32 → (∀ i < 2 ^ n, y[i]! = (nv (2 ^ n) a).eval (om (2 ^ n * c + i))) → ∀ I < 2 ^ n, (ifft n c y)[I]! = a I
  | 0, _, _, _, _, h, I, u => by simpa [show I = 0 by omega, eval_nv, Xp, ifft] using h 0 one_pos
  | n + 1, c, y, a, l, h, I, u => by
    obtain ⟨⟨l1, l2⟩, e⟩ := halves l
    have A := ifft_ok n (2 * c) y _ l1 fun i z => by rw [h i (by omega), (e i).1, eval_half _ l1 z]
    have C := ifft_ok n (2 * c + 1) (cut y (2 ^ n) (2 ^ n)) _ l2 fun i z => by rw [cut, tab_get _ z, h _ (by omega), (e i).2, eval_half _ l2 z]
    have f : ∀ i < 2 ^ n, (vadd (ifft n (2 * c) y) (ifft n (2 * c + 1) (cut y (2 ^ n) (2 ^ n))) (2 ^ n))[i]! = a (2 ^ n + i) := fun i z => by
      rw [vadd, tab_get _ z, A i z, C i z, om_odd]; linear_combination (a i + om (2 * c) * a (2 ^ n + i)) * CharTwo.two_eq_zero (R := F)
    rw [ifft]
    by_cases z : I < 2 ^ n
    · rw [app_l _ (by simpa), tab_get _ z, A I z, f I z, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 z)
      rw [app_r _ i (by simp), f i (by omega)]
/-- The coefficients of G from its values. -/
theorem ifft_G {m} (l : m ≤ 32) {G : B32[X]} (d : G.degree < (2 ^ m : ℕ)) {f : ℕ → F} (h : ∀ q < 2 ^ m, f q = algebraMap B32 F (G.eval (omB q))) {j} (u : 4 * j + 4 ≤ 2 ^ m) :
    pack4 (ifft m 0 (tab (2 ^ m) f)) j = ∑ l : Fin 4, cf B32 (4 * j + l) G • x4 l := by
  rw [pack4, sum_eq, sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [ifft_ok m 0 _ (fun I => cf F I (G.map (algebraMap B32 F))) (by simpa using Nat.pow_le_pow_right two_pos l) (fun q z => by
    rw [tab_get _ z, h q z, nv, ← nov_expand (degree_map_le.trans_lt d), Nat.mul_zero, Nat.zero_add, ← eval_map_apply]; rfl) _ (by omega), cf_map, x4_apply, Algebra.smul_def]
noncomputable def rowE (B k : ℕ) (T : V) (x : F) (r : ℕ) : F := (nv k fun I => T[B * I + r]!).eval x
theorem fft_pad {B m k c i r} {T : V} (s : T.size = B * k) (km : k ≤ 2 ^ m) (l : 2 ^ m * (c + 1) ≤ 2 ^ 32) (u : i < 2 ^ m) (v : r < B) :
    (fft B m c (PP.pad (B * 2 ^ m) T))[B * i + r]! = rowE B k T (om (2 ^ m * c + i)) r := by
  rw [(fft_ok B m c (PP.pad _ T) (tab_size _ _) l).2 i u r v, rowE, eval_nv, eval_nv]
  refine (sum_congr rfl fun I w => by rw [pad_get _ (lt_mul (mem_range.1 w) v)]).trans (sum_subset (range_subset_range.2 km) fun I _ w => ?_).symm
  rw [get_ge (s.trans_le ((Nat.mul_le_mul_left B (by simpa using w)).trans (Nat.le_add_right _ _))), zero_mul]
theorem colW_get (B) {w} (k T x) {r} (h : r < w) : (colW B w k T x)[r]! = rowE B k T x r := by
  rw [colW, tab_get _ h, sum_eq, rowE, eval_nv]
  exact sum_congr rfl fun I m => by rw [Xt_get _ _ (lt_lg (mem_range.1 m)), one_mul]
theorem inv_lt : ∀ m < 17, ∀ i < 16 * m, (invB m i).1 < m := by decide +kernel
theorem colB_eq {v : Lv} {l U q} {a : V} {o} (h : ∀ r < v.w, a[o + r]! = U q r) : colB (plc v.w) v.w a o = (tree v l U).col q := by
  rw [colB, plc, List.map_map]
  refine List.map_congr_left fun i m => ?_
  have := List.mem_range.1 m
  have := inv_lt (min 16 (v.w - 16 * (i / 256))) (by omega) (i % 256) (by omega)
  simp only [Function.comp]
  rw [tab_get _ (by omega), h _ (by omega), tf_bij.1 ((tf_tfi _).trans (tf_tfv _).symm)]
  simp; rfl
/-- The columns of t are the rows of T at the points. -/
def HonT (v : Lv) (B : ℕ) (T : V) (t : Tr) : Prop := (t.N = v.n ∧ t.nb = 16 * v.w) ∧ ∀ q, ∀ r < v.w, word v.w (t.at q) r = rowE B v.k T (om q) r
theorem treeP_ok {v : Lv} (h : Fine v) {B} (w : v.w ≤ B) (l) {T : V} (s : T.size = B * v.k) : (treeP (toX v) B l T).Ok ∧ HonT v B T (treeP (toX v) B l T).tr := by
  have c : ∀ q, (treeP (toX v) B l T).col q = (tree v l fun q => rowE B v.k T (om q)).col q := fun q => colB_eq fun r u => by rw [Nat.zero_add]; exact colW_get _ _ _ _ u
  have e : (treeP (toX v) B l T).tr = tree v l fun q => rowE B v.k T (om q) := congrArg (Tr.mk l v.n (16 * v.w)) (funext c)
  refine ⟨⟨e ▸ tree_ok h _ _, fun q (u : q < v.n) => Eq.trans ?_ (c q).symm⟩, e ▸ ⟨⟨rfl, rfl⟩, fun q r => tree_word _ _ _ _⟩⟩
  have n := h.n
  have m : 2 ^ lg v.k ≤ 2 ^ 26 := Nat.pow_le_pow_right two_pos (lg_le (by omega))
  have p := Nat.two_pow_pos (lg v.k)
  have a : q % 2 ^ (lg v.k + 3) / 2 ^ lg v.k = q / 2 ^ lg v.k % 8 := by rw [pow_add, Nat.mod_mul_right_div_self]; rfl
  have b : 8 * (q / 2 ^ (lg v.k + 3)) + q / 2 ^ lg v.k % 8 = q / 2 ^ lg v.k := by rw [pow_add, ← Nat.div_div_eq_div_mul]; omega
  have d := Nat.div_add_mod q (2 ^ lg v.k)
  simp only [treeP, show (toX v).k = v.k from rfl]
  rw [tab_get _ (Nat.mod_lt _ (Nat.two_pow_pos _)), a, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right _ _)), show ∀ f : ℕ → Task (Array Str), (tab 8 f).map Task.get =
    tab 8 fun s => (f s).get from fun f => by simp [tab, Function.comp_def], tab_get _ (by omega), b]
  refine (tab_get _ (Nat.mod_lt _ p)).trans (colB_eq fun r z => ?_)
  rw [fft_pad s (le_lg _) (by rw [Nat.mul_succ]; omega) (Nat.mod_lt _ p) (z.trans_le w), d]
theorem ft_ipc (h : ℕ) : ∀ n k (a b : V) v, a.size = 2 ^ n * h → b.size = 2 ^ n * h → v = ∑ i ∈ range (2 ^ n * h), a[i]! * b[i]! →
    Ft (fun o w => (o.1 = w.1 ∧ o.1.length = n) ∧ (w.2.1.size = h ∧ w.2.2.size = h) ∧ o.2 = ∑ i ∈ range h, w.2.1[i]! * w.2.2[i]! ∧
      ∀ j < h, w.2.1[j]! = fo (o.1.toArray[·]!) n (a[·]!) j ∧ w.2.2[j]! = fo (o.1.toArray[·]!) n (b[·]!) j) (XP.rounds (fun _ => XP.sumr id) n k v) (ipc n a b) (18 * n)
  | 0, _, _, _, _, sa, sb, e => .pure (by simpa [fo, eqN, tenN, sa, sb] using e)
  | n + 1, k, a, b, v, sa, sb, e => by
    rw [pow_succ', mul_assoc] at sa sb e
    refine Ft.le (n := 2 + (16 + (18 * n + 0))) (.send (by simp [ipMsg]) (.round (by decide) fun co _ _ => ?_)) (by omega)
    refine (ft_ipc h n (k + 1) _ _ _ (by simp [PP.fold, sa]) (by simp [PP.fold, sb]) ?_).bind fun o w ⟨h1, h2, h3, h4⟩ => .pure ⟨⟨congrArg _ h1.1, congrArg (· + 1) h1.2⟩, h2, h3, fun j l => ?_⟩
    · rw [e, ← ip_step _ sa sb]; rfl
    · have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ n) (Nat.succ_le_of_lt l))
      rw [Nat.add_comm n, ← fo_succ (x := co[0]!) (y := ((id co[0]! :: o.1).toArray[·]!)) rfl (sa ▸ this), ← fo_succ (x := co[0]!) (y := ((id co[0]! :: o.1).toArray[·]!)) rfl (sb ▸ this)]
      simpa [Nat.add_comm 1] using h4 j l
theorem ft_sums (h n) {a b : V} {v} (sa : a.size = 2 ^ n * h) (sb : b.size = 2 ^ n * h) (e : v = ∑ i ∈ range (2 ^ n * h), a[i]! * b[i]!) :
    Ft (fun o w => (o.1 = w.1.toArray ∧ o.1.size = n) ∧ (w.2.1.size = h ∧ w.2.2.size = h) ∧ o.2 = ∑ i ∈ range h, w.2.1[i]! * w.2.2[i]! ∧
      ∀ j < h, w.2.1[j]! = fo (o.1[·]!) n (a[·]!) j ∧ w.2.2[j]! = fo (o.1[·]!) n (b[·]!) j) (XL.sums n v) (ipc n a b) (18 * n) :=
  (ft_ipc h n 0 a b v sa sb e).fin fun _ _ x => ⟨⟨congrArg _ x.1.1, x.1.2⟩, x.2⟩
theorem fo_congr {y n j h} {a b : ℕ → F} (l : j < h) (e : ∀ i < 2 ^ n * h, a i = b i) : fo y n a j = fo y n b j :=
  sum_congr rfl fun _ m => congrArg _ (e _ (lt_mul l (mem_range.1 m)))
theorem ev_fold (R lm H) (W : ℕ → F) (Y : ℕ → F) (y h : V) : ∑ x ∈ range (2 ^ R * (2 ^ lm * H)), W x * cellT lm (eqt Y 1 R) y h (x % 2 ^ R) (x / 2 ^ R) =
    ∑ j ∈ range H, fo (y[·]!) lm (fo Y R W) j * h[j]! := by
  simp only [sum_mul_range, fo, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u a => sum_congr rfl fun r b => ?_
  rw [mod_of (mem_range.1 b), div_of (mem_range.1 b), cellT, mod_of (mem_range.1 a), div_of (mem_range.1 a), eqt_N _ (mem_range.1 b)]; ring
theorem fo_rows {R w} (l : w ≤ 2 ^ R) {T : V} (z : ∀ x, w ≤ x % 2 ^ R → T[x]! = 0) (Y I) : fo Y R (T[·]!) I = ∑ r ∈ range w, eqN Y R r * T[2 ^ R * I + r]! :=
  (sum_subset (range_subset_range.2 l) fun r m n => mul_eq_zero_of_right _ (z _ (by rw [mod_of (mem_range.1 m)]; simpa using n))).symm
theorem fo_eval (n H y) (a : ℕ → F) (x : F) : (nv H (fo y n a)).eval x = ∑ u ∈ range (2 ^ n), eqN y n u * (nv H fun j => a (2 ^ n * j + u)).eval x := by
  simp only [eval_nv, fo, sum_mul, mul_sum, mul_assoc]; exact sum_comm
theorem part_ev (H) (t : ℕ → F) (x : F) : ∑ a, x4 a * aeval x (∑ j ∈ range H, C (x4.repr (t j) a) * XB j) = (nv H t).eval x := by
  simp only [eval_nv, ← smul_eq_C_mul, map_sum, map_smul, mul_sum, mul_smul_comm, aeval_XB]
  exact sum_comm.trans (sum_congr rfl fun j _ => by simp only [← smul_mul_assoc, ← sum_mul, x4.sum_repr])
theorem pack_g {n : ℕ} (g : B32[X]) (d : g.degree < (4 * n + 3 : ℕ)) : let w := (List.range (n + 1)).map fun j => PP.tfi (∑ l : Fin 4, cf B32 (4 * j + l) g • x4 l)
    (∃ s : Str, s ++ zero 4 = w.flatMap F.bytes) ∧
    g = ∑ i ∈ range (4 * n + 3), C (s32 (w.toArray[i / 4]!.toNat >>> (32 * (i % 4)))) * XB i := by
  let a := fun j => PP.tfi (∑ l : Fin 4, cf B32 (4 * j + l) g • x4 l)
  have e : ∀ j (l : Fin 4), s32 ((a j).toNat >>> (32 * l.1)) = cf B32 (4 * j + l) g := fun j l => by rw [← x4_repr, tf_tfi, Basis.repr_sum_self]
  have z : (a n).toNat / 256 ^ 12 = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [show 256 ^ 12 = 2 ^ (32 * 3) by norm_num, ← Nat.shiftRight_eq_div_pow, Nat.zero_testBit]
    by_cases l : i < 32
    · exact b2_inj ((tf32_repr _ ⟨i, l⟩).symm.trans (by rw [show s32 (_ >>> (32 * 3)) = cf B32 (4 * n + 3) g from e n 3, cf_ge d le_rfl]; simp [b2]))
    · rw [Nat.testBit_shiftRight, F.bit_toNat, F.bit_ge _ (by omega)]
  refine ⟨⟨((List.range n).map a).flatMap F.bytes ++ le 12 (a n).toNat, ?_⟩, (nov_expand d).trans (sum_congr rfl fun i m => ?_)⟩
  · rw [List.range_succ, List.map_append, List.flatMap_append, List.append_assoc]
    refine congrArg _ (Eq.trans ?_ (List.append_nil _).symm)
    rw [← le_val (a n).bytes, bytes_len, val_bytes, le_add 12 4, z]; rfl
  · have := mem_range.1 m
    rw [show ((List.range (n + 1)).map a).toArray[i / 4]! = a (i / 4) by simp [show i / 4 < n + 1 by omega], e _ ⟨i % 4, by omega⟩, Nat.div_add_mod]
/-- x j and its prover accept the table T on tree number j after a true claim, at cost n. -/
def RunsF (v : Lv) (R : ℕ) (x : ℕ → XP Claim → XP (List Tree)) (xp : ℕ → V → PP V → PP Unit) (n : ℕ) : Prop := ∀ (Us : List Tb) cl cp (T : V) m σ (Z : List Tree → List Tb → Prop),
  (∀ (t : Tb) Os cx ts, HonT v (2 ^ R) T t.tr → List.length ts = List.length Os → Z (⟨v.n, v.w, v.lm, v.H, cx⟩ :: ts) (Us ++ t :: Os)) →
  (T.size = 2 ^ R * v.k ∧ ∀ x, v.w ≤ x % 2 ^ R → T[x]! = 0) → (∀ t, FA (Us ++ [t]) cl cp m (TC R v.lm v.k T)) → σ ≤ 1 → Fz Z Us σ (x Us.length cl) (xp Us.length T cp) (m + n)
end SealLevels
end ByteValidator
