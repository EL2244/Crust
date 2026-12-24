import Hiding.Proofs.ReleaseInduction
import Hiding.Proofs.ZeroBitTapes
/-! Tagged plays: each cell is used once; marked points follow their links; marks are fair. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open CallFormat MarkedBlocks Function
variable {α : Type} {R : ℕ}
def tagG (j : ℕ) (i : Fin 7) (no : ℕ) (k : Fin 2) : ℕ := 1 + 4 * (min 1 (i + no) + 2 * (k + 2 * i + 16 * j))
def tagA (j : ℕ) (i : Fin 3) : ℕ := 4 * (min 1 i.1 + 2 * (i + 16 * j))
theorem tagG_eq (j i no k) : let u := tagG j i no k; u % 4 = 1 ∧ u / 4 = min 1 (i + no) + 2 * (k + 2 * i + 16 * j) ∧ u / 8 = k + 2 * i + 16 * j ∧ u / 16 % 8 = i ∧
    u / 128 = j ∧ u % 128 = 1 + 4 * min 1 (i + no) + 8 * k + 16 * i := by
  have := min_le_left 1 (i + no)
  unfold tagG
  generalize min 1 (i + no) = f at *
  have : (1 + 4 * (f + 2 * (k + 2 * i + 16 * j))) / 16 = i + 8 * j := by omega
  dsimp only
  omega
def cT (_ : Pt) (m : Mark) (a : Ans) : Prop := m.u % 4 = 1 → val (a 0).1 % 2 ^ (if m.u / 16 % 8 = 6 then 20 else 18) = 0
theorem cT_G {p j i no k a b c d e y} : cT p ⟨tagG j i no k, a, b, c, d, e⟩ y ↔ val (y 0).1 % 2 ^ bts i = 0 := by
  simp only [cT, tagG_eq, forall_const, bts, Fin.ext_iff]; rfl
abbrev Cell (R : ℕ) := Fin R × (Fin 7 × Fin 2 ⊕ Fin 3)
def cdz : Cell R → ℕ × ℕ
  | (j, .inl (i, k)) => (1, k + 2 * i + 16 * j)
  | (j, .inr i) => (0, i + 16 * j)
theorem cdz_inj : Injective (cdz (R := R)) := by
  rintro ⟨j, ⟨i, k⟩ | i⟩ ⟨j', ⟨i', k'⟩ | i'⟩ e <;> simp only [cdz, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at e ⊢ <;> omega
variable (R) in
noncomputable def idz (m : Mark) : Option (Cell R) := partialInv cdz (m.u % 4, m.u / 8)
theorem idz_iff {m} {x : Cell R} : idz R m = some x ↔ cdz x = (m.u % 4, m.u / 8) := partialInv_of_injective cdz_inj _ _
variable (R) in
def fsz (m : Mark) : Option (Fin R) := if h : m.u % 128 < 2 ∧ m.u / 128 < R then some ⟨_, h.2⟩ else none
theorem fsz_iff {m} {q : Fin R} : fsz R m = some q ↔ m.u % 128 < 2 ∧ m.u / 128 = q := by
  unfold fsz; split_ifs <;> simp only [Option.some.injEq, Fin.ext_iff, false_iff] <;> omega
variable (R) in
def Okz (n : ℕ) (t : Q α) : Prop := (Once cT (idz R) t ∧ Once ⊤ (fsz R) t) ∧ All (fun m => m.u % 4 < 2 → n ≤ m.u / 4) t
theorem Okz.le {n n'} {t : Q α} (h : Okz R n t) (l : n' ≤ n) : Okz R n' t := h.imp_right (All.mono fun _ x y => l.trans (x y))
theorem Okz.ask {n p o} {k : Ans → Q α} (h : ∀ y, ∃ n', Okz R n' (k y) ∧ n ≤ n' ∧ ∀ m ∈ o, m.u % 4 < 2 → n ≤ m.u / 4 ∧ (cT p m y → 2 * (m.u / 8) + 2 ≤ n') ∧
    (m.u % 128 < 2 → m.u / 4 < n')) : Okz R n (.ask p o k) := by
  refine ⟨⟨fun y => ?_, fun y => ?_⟩, fun m u v => (h default).elim fun _ x => (x.2.2 m u v).1, fun y => (h y).elim fun _ x => (x.1.le x.2.1).2⟩ <;> obtain ⟨n', a, -, b⟩ := h y
  · refine ⟨a.1.1, fun m u x v w => a.2.mono fun m' z t => ?_⟩
    have e := Prod.mk.inj ((idz_iff.1 v).symm.trans (idz_iff.1 t))
    have : m.u % 4 < 2 := by have := congrArg Prod.fst (idz_iff.1 v); rcases x with ⟨_, ⟨_, _⟩ | _⟩ <;> simp only [cdz] at this <;> omega
    have := (b m u this).2.1 w
    omega
  · refine ⟨a.1.2, fun m u x v _ => a.2.mono fun m' z t => ?_⟩
    have := fsz_iff.1 v
    have := fsz_iff.1 t
    have := (b m u (by omega)).2.2
    omega
theorem Okz.idle {n} (p) (k k' : Ans → Q α) (h : ∀ y, (fun t _ => Okz R n t) (k y) (k' y)) : (fun t _ => Okz R n t) (Q.ask p none k) (Q.ask p none k') :=
  .ask fun y => ⟨n, h y, le_rfl, nofun⟩
theorem Okz.call {n a ro d o} {k : Ans → Q α} (h : ∀ p, Okz R n (.ask p o k)) : Okz R n (callQ a ro d o k) := chain_rel (R := fun t _ => Okz R n t) Okz.idle (n' := o) (e' := k) h ..
theorem drop7 {i} (h : i < 7) : (List.finRange 7).drop i = ⟨i, h⟩ :: (List.finRange 7).drop (i + 1) := by rw [List.drop_eq_getElem_cons (by simpa)]; simp
variable {d : Rz} {j : ℕ} {put use} {e : List Str → Q α}
attribute [local irreducible] tries callQ in
theorem rounds_ok (u : ∀ y, Okz R (32 * (j + 1)) (e y)) : ∀ m i, i + m = 7 → ∀ w l ds ns cs, Okz R (4 * i + 32 * j) (rounds d (tagG j) put use e ((List.finRange 7).drop i) w l ds ns cs)
  | 0, _, rfl, _, _, _, _, _ => (u _).le (by omega)
  | m + 1, i, h, w, l, ds, ns, cs => by
    have lt : i < 7 := by omega
    rw [drop7 lt]
    refine (tries_ind (P := fun no k t => Okz R (min 1 (i + no) + 2 * k + 4 * i + 32 * j) t) (fun _ _ => (u _).le (by omega)) (fun no x k t v => .call fun p => .ask fun y => ?_)
      _ 0 0 rfl).le (by omega)
    clear x
    replace v := v y
    simp only [Option.mem_def, Option.some.injEq, forall_eq', cT_G, tagG_eq]
    split_ifs at v with z
    · obtain ⟨rfl, v⟩ | v | ⟨_, v⟩ := v
      exacts [⟨_, v, by dsimp only [Fin.val_one, Fin.val_zero]; omega⟩, ⟨32 * (j + 1), v ▸ u _, by omega⟩,
        ⟨4 * (i + 1) + 32 * j, v ▸ rounds_ok u m (i + 1) (by omega) .., by omega⟩]
    · exact ⟨_, v, by omega⟩
theorem three_ok {q : Req 1} {a b c x put use} (u : ∀ y, Okz R (32 * (j + 1)) (e y)) : Okz R (32 * j) (three q a b c x (tagA j) put use e) :=
  .call fun _ => .ask fun _ => ⟨32 * j + 2, .call fun _ => .ask fun _ => ⟨32 * j + 4, .call fun _ => .ask fun _ => ⟨_, u _, by omega, fun | _, rfl => by simp [tagA]; omega⟩,
    by omega, fun | _, rfl => by simp [tagA]; omega⟩, by omega, fun | _, rfl => by simp [tagA]; omega⟩
def Hdz (p : Pt) (m : Mark) (b : Bool) : Prop := m.u % 4 = 0 ∧ p.drop 68 = (if b then m.shade else (H m.c1).take 60) ∨ m.u % 4 = 1 ∧ ∃ no < 2 ^ 29,
  (p.drop 64).take 60 = (H (frame 31 (7 * 2 ^ 40 + 7 * 2 ^ 32 + no) (if b then m.shade else m.c1.take 128))).take 60
theorem sheaf_top (i w) : ∃ y : Str, y.length = 128 ∧ ∀ no, sheaf i no w 2 0 = frame 31 (7 * 2 ^ 40 + (i + 1) * 2 ^ 34 + 3 * 2 ^ 32 + no) y := by
  simp only [sheaf.eq_2 _ _ _ 0 1, two]
  split_ifs
  exacts [⟨_, by simp [H_len], fun _ => rfl⟩, ⟨H (sheaf i 0 w 1 0) ++ zero 64, by simp [H_len], fun _ => by simp [frame, H_len, zero]⟩]
theorem tl_len (o i s) : (tlZ o i s).length = 64 := by simp [tlZ, H_len]
theorem tl_60 (o i s) : (tlZ o i s).take 60 = (H s).take 60 := by rw [tlZ, List.append_assoc, List.take_left' (by simp [H_len])]
theorem gb_flag {g ro s z} (a : gb g 4 ro s = some z) (l : ro.length = 40) : ¬ z.1[1]! < 2 := by
  obtain ⟨f, _, _, _, e, u⟩ := gb_abs a l
  have := u.wf.2.1
  rw [e]
  exact show ¬ Fin.ofNat 256 (f + 2) < 2 by interval_cases f <;> decide
variable {Bf gT} (O : Ord gT Bf) (jR : j < R)
set_option quotPrecheck false in
local notation "Gz" => Gd (fun m : Mark => m.u % 4 < 2) (fsz R) Hdz Bf gT
theorem Gd.call {ro s n A D g} {e : Ans → Q α} (l : Le g gT) (h : ∀ g' z, Le g' gT → gb gT 4 (role ro) s = some z → Gz (.ask z.1 n e) A D g') : Gz (callQ 4 ro s n e) A D g :=
  Gd.chain one_lt_two l fun g' z _ u v => h g' z u (u.go v)
theorem lnk_bf (O : Ord gT Bf) {s z p b i} (gz : gb gT 4 rQ s = some z) (e : gT p = some b) (l : 0 < i ∧ i < 7) (ln : s.length = 192 + 64 * i) (w : (s.drop 96).take 32 = lnk b) : Bf p z.1 := by
  by_cases u : i = 5
  exacts [gb_str O gz roles.2.2.2 e (by rw [ln, u]) w, gb_win O gz roles.2.2.2 e (if (i - 1) % 5 = 0 then 1 else 0) (16 * ((i - 1) % 5)) 96 (by simp; omega)
    (by rw [ln]; split <;> omega) (by rw [ln]; split <;> omega) (.inr w)]
theorem sheaf_inj {i w a b} (l : i < 7) (u : a < 2 ^ 31 ∧ b < 2 ^ 31) (e : sheaf i a w 2 0 = sheaf i b w 2 0) : a = b :=
  let ⟨_, _, h⟩ := sheaf_top i w; Nat.add_left_cancel (ExecLedger.frame_inj (by omega) (by omega) ((h a).symm.trans (e.trans (h b)))).1.2
theorem sheaf_0 (w no) : sheaf 0 no w 2 0 = frame 31 (7 * 2 ^ 40 + 7 * 2 ^ 32 + no) ((sheaf 0 0 w 2 0).take 128) := by
  obtain ⟨y, l, h⟩ := sheaf_top 0 w
  rw [h, h, frame.eq_1 _ (_ + 0), List.append_assoc, List.take_left' l]
  exact congrArg (frame 31 · y) (by omega)
theorem bts_lt {i no} (h : no < 0 + 2 ^ (bts i + 11)) : no < 2 ^ 31 ∧ (i.1 = 0 → no < 2 ^ 29) := by unfold bts at h; split at h <;> omega
attribute [local irreducible] callQ H sheaf tries
include O jR
theorem rounds_gd (hd : d.hd.length = 96) (u : ∀ y A D g, Le g gT → Gz (e y) A D g) : ∀ m i, i + m = 7 → ∀ w l ds ns cs A D g, l.length = 32 → ds.length = 64 * i → Le g gT →
    (i = 0 ∨ D = ⊥ ∧ ∃ p y, gT p = some y ∧ l = lnk y ∧ A = Bf p) → Gz (rounds d (tagG j) put use e ((List.finRange 7).drop i) w l ds ns cs) A D g
  | 0, _, rfl, _, _, _, _, _, _, _, _, _, _, x, _ => u _ _ _ _ x
  | m + 1, i, h, w, l, ds, ns, cs, A, D, g, ll, ld, x, a => by
    have lt : i < 7 := by omega
    let mk := fun no k => (⟨tagG j ⟨i, lt⟩ no k, d.pre, sheaf i no w 2 0, sheaf i no w 2 0, d.w', put ⟨i, lt⟩ k⟩ : Mark)
    let Dn := fun no (x : Pt) (m : Mark) => ∃ no' < no, m.c1 = sheaf i no' w 2 0 ∧ x.drop 64 = tlZ d.o i m.c1
    rw [drop7 lt]
    refine tries_ind (P := fun no k t => ∀ A' D g, Le g gT → (i = 0 ∧ no = 0 ∧ k = 0 ∨ A' = (if i = 0 then (Hdz · (mk 0 0) false) else A) ∧ D ≤ Dn no) → Gz t A' D g)
      (fun _ _ _ _ _ x _ => u _ _ _ _ x) (fun no nM k t v A' D g x a' => Gd.call x fun g z l2 gz => ?_) _ 0 0 rfl _ _ _ x
      (or_iff_not_imp_left.2 fun n => have : i ≠ 0 := fun z => n ⟨z, rfl, rfl⟩; ⟨(if_neg this).symm, (a.resolve_left this).1 ▸ bot_le⟩)
    replace nM := bts_lt nM
    have tl := gb_tail gz roles.2.2.2 (by simp [hd]; omega) (tl_len ..)
    have ln : (d.hd ++ l ++ ds ++ tlZ d.o i (sheaf i no w 2 0)).length = 192 + 64 * i := by simp [hd, ll, ld, tl_len]; omega
    refine .inr ⟨mk no k, rfl, gb_flag gz roles.2.2.2, if i = 0 then (Hdz · (mk 0 0) false) else A, if no = 0 then ⊥ else D, ?_, ?_, fun m' q => ?_, fun b g' _ l3 l4 => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, q⟩ := a'
      · exact .inr ⟨Option.ne_none_iff_exists'.2 ⟨⟨j, jR⟩, fsz_iff.2 (by simp [mk, tagG_eq])⟩, rfl⟩
      · exact .inl ⟨rfl, ite_eq_right_iff.2 fun n => bot_le.antisymm fun _ _ c => (q _ _ c).elim fun _ c => Nat.not_lt_zero _ (n ▸ c.1)⟩
    · split_ifs with c
      · subst c
        exact .inr ⟨(tagG_eq ..).1, no, nM.2 rfl, by rw [tl, tl_60, sheaf_0]; rfl⟩
      · obtain ⟨-, p, b, e1, rfl, rfl⟩ := a.resolve_left c
        exact lnk_bf O gz e1 ⟨Nat.pos_of_ne_zero c, lt⟩ ln (by simp only [List.append_assoc]; exact sl_mid _ hd ll)
    · split_ifs at q with c
      · exact q.elim
      obtain ⟨no', q1, q2, q3⟩ := (a'.resolve_left fun z => c z.2.1).2 _ _ q
      exact ⟨fun z => q1.ne (sheaf_inj lt ⟨q1.trans nM.1, nM.1⟩ (q2.symm.trans z)), (tl_60 ..).symm.trans ((congrArg _ (q3.symm.trans tl)).trans (tl_60 ..))⟩
    · have k' : ∀ k, _ → (∃ D', ((if no = 0 then ⊥ else D) ≤ D' ∧ D' z.1 (mk no k)) ∧ Gz (t b) (if i = 0 then (Hdz · (mk 0 0) false) else A) D' g') := fun k q =>
        ⟨Dn (no + 1), ⟨by split_ifs with c; exacts [bot_le, fun _ _ z => ((a'.resolve_left fun z => c z.2.1).2 _ _ z).imp fun _ => .imp_left Nat.lt_succ_of_lt],
          no, Nat.lt_succ_self _, rfl, tl⟩, q⟩
      replace v := v b
      split at v
      · obtain ⟨-, v⟩ | v | ⟨_, v⟩ := v
        exacts [.inl (k' _ (v _ _ _ l3 (.inr ⟨rfl, le_rfl⟩))), .inr (v ▸ u _ _ _ _ l3), .inr (v ▸ rounds_gd hd u m (i + 1) (by omega) _ _ _ _ _ _ _ _ (lnk_len _)
          (by rw [List.length_append, ld, tl_len]; rfl) l3 (.inr ⟨rfl, _, _, l3 _ _ l4, rfl, rfl⟩))]
      · exact .inl (k' _ (v _ _ _ l3 (.inr ⟨rfl, le_rfl⟩)))
theorem three_gd (O2 : OrdCross gT Bf) {q : Req 1} {a b c x put use} (u : ∀ y A D g, Le g gT → Gz (e y) A D g) (A D g) (l : Le g gT) : Gz (three q a b c x (tagA j) put use e) A D g := by
  refine Gd.call l fun _ z _ gz => .inr ⟨_, rfl, gb_flag gz rQa_len, _, ⊥, .inr ⟨Option.ne_none_iff_exists'.2 ⟨⟨j, jR⟩, fsz_iff.2 (by simp [tagA]; omega)⟩, rfl⟩,
    .inl ⟨by simp [tagA], ?_⟩, nofun, fun _ _ _ l y => .inr (Gd.call l fun _ _ _ gz => .inr ⟨_, rfl, gb_flag gz rQa_len, _, _, .inl ⟨rfl, rfl⟩,
      gb_str2 O O2 gz rQa_len (l _ _ y) (.inl ((inq_ok q (lnk_len _)).1.trans (by simp [nxOf, H_len]))) (inq_ok q (lnk_len _)).2, nofun, fun _ _ _ l y =>
    .inr (Gd.call l fun _ _ _ gz => .inr ⟨_, rfl, gb_flag gz rQa_len, _, _, .inl ⟨rfl, rfl⟩,
      gb_str2 O O2 gz rQa_len (l _ _ y) (.inr ((inq_ok q (lnk_len _)).1.trans (by simp [nxOf, H_len]))) (inq_ok q (lnk_len _)).2, nofun, fun _ _ _ l _ => .inr (u _ _ _ _ l)⟩)⟩)⟩
  rw [inq, show le 28 q.g = _ from le_add 24 4 _, ← List.append_assoc, List.append_assoc _ (le 4 _)] at gz
  exact (List.drop_drop (i := 4) (j := 64)).symm.trans ((congrArg _ (gb_tail gz rQa_len (by simp [q.ty.2]; omega) (by simp [H_len]))).trans (List.drop_left' (le_len ..)))
omit O jR
theorem Le.dig {g g' : Log} (h : Le g g') {a ro s z} (x : dig g a ro s = some z) : dig g' a ro s = some z :=
  let ⟨u, y, a, b, c⟩ := dig_iff.1 x; dig_iff.2 ⟨u, y, h.go a, h _ _ b, c⟩
theorem FairZ.mono {g g' p m} (h : Le g g') : FairZ g p m → FairZ g' p m := .imp_left fun x n => (x n).imp fun _ => .imp fun _ =>
  .imp (.imp_left h.go) (.imp h.go (.imp_right (.imp fun _ => h.dig)))
variable {W : Warden} {B : Prover W.Files} {n : ℕ}
theorem play_fair {β : Type} {Ω σ} {e : β → ℕ → Q α} (u : ∀ o j g ms, Al Ω (fun g _ p m _ => FairZ g p m) (e o j) g ms) (Z : Hg W.Files β) :
    ∀ j g ms, Al Ω (fun g _ p m _ => FairZ g p m) (Z.play B n σ e j) g ms := by
  let P := fun (t _ : Q α) => ∀ g ms, Al Ω (fun g _ p m _ => FairZ g p m) t g ms
  let N := fun x y (t _ : Q α) => ∀ g ms, (∃ d, dig g 1 rNx x = some (y, d)) → Al Ω (fun g _ p m _ => FairZ g p m) t g ms
  have r : ∀ p k k', (∀ y, P (k y) (k' y)) → P (.ask p none k) (.ask p none k') := fun _ _ _ h _ _ => ⟨nofun, fun _ _ _ _ _ _ _ => h _ _ _⟩
  rw [play_eq]
  refine gen_rel (R := fun _ => P) (N := fun _ => N) (rel' := fun _ => relT B n fun _ _ _ => 1) (app' := fun _ => appT n fun _ => 0) .rfl (fun _ => rfl) (fun _ => r) (fun _ _ _ h => ⟨h, fun _ _ _ _ _ => h _ _⟩)
    (fun _ _ _ _ h _ _ => .call fun _ _ z _ _ a => ⟨nofun, fun y _ _ l _ b _ => h _ _ _ ⟨_, dig_iff.2 ⟨z, y, l.go a, b, Prod.ext (congrArg (List.take 32) (List.append_nil _)) rfl⟩⟩⟩)
    (fun _ _ _ _ _ _ c h _ _ => ⟨fun | _, rfl => ⟨(· rfl |>.elim), fun z => (c.resolve_left fun y => nomatch y.symm.trans z).2⟩, fun _ _ _ _ _ _ _ => h _ _⟩)
    (fun _ _ m _ m' k _ h => Option.some.inj (m.symm.trans m') ▸ ⟨fun _ _ J f => ?_, fun _ q _ _ => idle_rel r (t' := k []) (three_rel (R := P) (tag' := 0) (put' := default) (e' := k)
      (fun _ _ _ _ _ _ _ _ l1 l2 h _ _ => .call fun _ _ z _ _ a =>
        ⟨fun | _, rfl => ⟨fun _ => ⟨_, _, .inl ⟨a, by rw [(inq_ok _ l1).1]; omega⟩⟩, nofun⟩, fun _ _ _ _ _ _ _ => h _ rfl _ _⟩) h)⟩) (e' := e) u Z
  generalize hN : N (hdX J).pre (hdX J).nx = N'
  refine rounds_rel (R := N') ?_ ?_ _ _ _ _ _ _ <;> subst hN
  · refine fun _ _ _ _ _ _ _ _ h _ _ ⟨_, x⟩ => .call fun _ _ z l _ a => ⟨fun | _, rfl => ⟨fun _ => ⟨_, _, .inr ⟨a, rfl, _, (l.dig x).trans (congrArg some (Prod.ext ?_ rfl))⟩⟩, nofun⟩,
      fun _ _ _ l' _ _ _ => h _ (fun _ => rfl) _ _ ⟨_, l'.dig (l.dig x)⟩⟩
    simp only [rzOf, List.append_assoc]
    exact (sl_mid _ f.hd.1.1 f.hd.1.2.1).symm
  · exact fun _ _ _ _ => h _ _ _
end ByteValidator
