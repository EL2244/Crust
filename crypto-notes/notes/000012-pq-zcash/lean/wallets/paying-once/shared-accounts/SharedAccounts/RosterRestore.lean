import SharedAccounts.FoundOnceRestore
/-! Restore, the roster read back from a seal, and the end in the game's words. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d : Nat} {m : Mask W} {KL : W → W × W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {z : WB W} {iss : W → List (Card W)}
/-- any t to r places whose pairs open their leaves fill S's rows; only their keys stand at ports -/
theorem rows_full {t : U} {l : List W} {hv} (pr : Nat → W × W) (s : List Nat) (msg : W) (rl : r < 2 ^ 64) (dl : d ≤ 64) (n : l.length ≤ 2 ^ d) (ne : s ≠ [])
    (a : ∀ i ∈ s, l[i]? = some (o.H DomainTagNumber.kl [(pr i).1, (pr i).2])) (tl : t.toNat ≤ s.length) (b : s.length ≤ r) (q : s.Pairwise (· < ·)) :
    (rowsL o r d t l hv pr s).map Row.shape = (quorum r d).shape ∧
      allOk ((quorum r d).met (val o) (auOf (val o) 1 d t [root o DomainTagNumber.kn d l, hv]) msg (rowsL o r d t l hv pr s)) ∧
      ∀ x ∈ ports (val o) msg (rowsL o r d t l hv pr s), ∃ i ∈ s, x = ((pr i).1, msg) := by
  let row (i : Nat) : Row W U Bool := ⟨[(pr i).1, (pr i).2], [], [], pathOf o DomainTagNumber.kn d l i⟩
  have lt : ∀ i ∈ s, i < l.length := fun i h => (List.getElem?_eq_some_iff.1 (a i h)).1
  have m : ∀ k ∈ s ++ replicate (r - s.length) (s.getLastD 0), k ∈ s := fun k h => (mem_append.1 h).elim id fun h => by
    rw [eq_of_mem_replicate h]; cases s; exact (ne rfl).elim; simp [getLastD]
  have c := fun k h => have i := lt k (m k h); path_tr (o := o) DomainTagNumber.kn d l k i (by omega)
  have u : ∀ k ∈ s ++ replicate (r - s.length) (s.getLastD 0), ((row k).under (val o) (root o DomainTagNumber.kn d l)).2.ok := fun k h => by
    have := (c k h).1; simpa [Row.under, row, Chk.ok, Alg.tt, getD_eq_getElem?_getD, a k (m k h), val] using this
  have v : (s.map fun k => (row k).place (val o)).Pairwise (· < ·) := pairwise_map.2 (q.imp_of_mem fun {x y} hx hy z => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) dl; have := lt x hx; have := lt y hy
    simp only [Row.place, row, val, ofBits]
    rw [path_idx _ _ _ _ _ (by omega), path_idx _ _ _ _ _ (by omega), UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega)
  refine ⟨?_, ?_, ?_⟩
  · simp only [rowsL, quorum, map_cons, map_map]
    refine congrArg _ (eq_replicate_iff.2 ⟨by simp; omega, ?_⟩)
    simp only [forall_mem_map]; intro k h; simp [Row.shape, (c k h).2]
  · cases s with
    | nil => exact (ne rfl).elim
    | cons x s =>
      simp only [rowsL, quorum, quorumMet, allOk, forall_mem_cons, cons_append, map_cons, length_cons] at u tl b ⊢
      exact ⟨by simp [Chk.ok], u.1, rise_full _ _ row s _ u.2 1 _ (by simp; omega) (by simpa [Nat.add_comm] using tl) v⟩
  · simp only [rowsL, ports, tail_cons, map_map, forall_mem_map]; exact fun k h => ⟨k, m k h, rfl⟩
/-- Seeds sd i (i in s, t to r rising places) that find R in the signed part h: from what ANY ONE of them reads, and the signers' pairs, S's rows
    are met on the account's avk; each device takes its card and tag, which stand on that avk and view root. Nothing but seeds and h is read. -/
theorem restore {h : Hd W} {R : Jn W} {sd : Nat → W} {s : List Nat} (rl : r < 2 ^ 64) (dl : d ≤ 64) (fr : R.fits d = true) (f : ∀ i ∈ s, Finds o P d m KL iss (sd i) h R i)
    (tl : R.t.toNat ≤ s.length) (b : s.length ≤ r) (q : s.Pairwise (· < ·)) (msg : W) : ∀ i ∈ s, ∃ u, opn o d m (findKey o (sd i)) h = some u ∧
      let x := u.card o KL d (sd i); let rows := rowsL o r d u.t u.lv (o.H DomainTagNumber.hv [u.vr o]) (fun j => myLeaf o KL (sd j) u.label) s
      x.ok o P d (sd i) (u.tag o) = true ∧ x.avk o d (sd i) = (R.op o P d []).avk o d ∧ x.view o (sd i) = (R.op o P d []).vr o ∧
      rows.map Row.shape = (quorum r d).shape ∧ allOk ((quorum r d).met (val o) ((R.op o P d []).avk o d) msg rows) ∧
      ∀ y ∈ ports (val o) msg rows, ∃ j ∈ s, ∃ v, opn o d m (findKey o (sd j)) h = some v ∧ y = ((v.card o KL d (sd j)).key, msg) := fun i mi => by
  obtain ⟨u, ou, eu, ok, _, _⟩ := f i mi
  simp only [Jn.fits, Bool.and_eq_true, decide_eq_true_eq] at fr
  obtain ⟨g1, g2, g3⟩ := rows_full (o := o) (t := R.t) (hv := o.H DomainTagNumber.hv [(R.op o P d []).vr o]) (fun j => myLeaf o KL (sd j) R.label) s msg rl dl fr.2 (ne_nil_of_mem mi)
    (fun j mj => let ⟨_, _, _, _, _, e⟩ := f j mj; e) tl b q
  refine ⟨u, ou, ok, ?_⟩
  rw [eu]
  refine ⟨rfl, rfl, g1, g2, fun y my => ?_⟩
  obtain ⟨j, mj, rfl⟩ := g3 y my
  obtain ⟨v, ov, ev, _⟩ := f j mj
  exact ⟨j, mj, v, ov, by rw [ev]; rfl⟩
theorem flat3 {α} (z : α) (a b c : Nat → α) : ∀ n i, i < n → let l := (range n).flatMap fun i => [a i, b i, c i]
    l.length = 3 * n ∧ l.getD (3 * i) z = a i ∧ l.getD (3 * i + 1) z = b i ∧ l.getD (3 * i + 2) z = c i := by
  have len : ∀ n, ((range n).flatMap fun i => [a i, b i, c i]).length = 3 * n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [range_succ, flatMap_append, length_append, ih]; rfl
  intro n
  induction n with
  | zero => nofun
  | succ n ih =>
    intro i h
    refine ⟨len _, ?_⟩
    simp only [range_succ, flatMap_append, getD_eq_getElem?_getD]
    by_cases e : i < n
    · have := (ih i e).2
      simp only [getD_eq_getElem?_getD] at this
      rw [getElem?_append_left (by rw [len]; omega), getElem?_append_left (by rw [len]; omega), getElem?_append_left (by rw [len]; omega)]; exact this
    · obtain rfl : i = n := by omega
      rw [getElem?_append_right (by rw [len]; omega), getElem?_append_right (by rw [len]; omega), getElem?_append_right (by rw [len]; omega), len]; simp
theorem range_getD {α} (z : α) (l : List α) : (range l.length).map (l.getD · z) = l := ext_getElem (by simp) fun i _ h => by simp [h]
structure Mask.Law (o : Ops W) (m : Mask W) : Prop where
  x : ∀ a p, m.x (m.x a p) p = a
  nat : ∀ n : Nat, n < 2 ^ 256 → m.nat (o.num n) = n
/-- The holder of place i's part reads the roster back. -/
theorem try_seal (k : Mask.Law o m) {A f i cs} {y : Op W} (l : i < y.lv.length) (n : y.lv.length < 256) (tg : y.tags.length = y.lv.length)
    (p : cs[i]? = some (partOf o f (nu o y.label))) : tryAt o m f A (sealOf o m A y cs) i = some { y with p := i } := by
  have g : ∀ j < y.lv.length, (sealOf o m A y cs).getD (5 + 3 * j) (zero o) = m.x y.vf (wrapPad o (cs.getD j (zero o)) A) ∧
      (sealOf o m A y cs).getD (6 + 3 * j) (zero o) = m.x (y.lv.getD j (zero o)) (sealPad o y.vf A (6 + 3 * j)) ∧
      (sealOf o m A y cs).getD (7 + 3 * j) (zero o) = m.x (y.tags.getD j (zero o)) (sealPad o y.vf A (7 + 3 * j)) := fun j h => by
    have := (flat3 (zero o) (fun i => m.x y.vf (wrapPad o (cs.getD i (zero o)) A)) (fun i => m.x (y.lv.getD i (zero o)) (sealPad o y.vf A (6 + 3 * i)))
      (fun i => m.x (y.tags.getD i (zero o)) (sealPad o y.vf A (7 + 3 * i))) _ j h).2
    rw [show 5 + 3 * j = 3 * j + 5 by omega, show 6 + 3 * j = 3 * j + 1 + 5 by omega, show 7 + 3 * j = 3 * j + 2 + 5 by omega] at *
    exact this
  have t := y.t.toNat_lt
  have w : (y.t.toNat + 2 ^ 64 * y.lv.length) / 2 ^ 64 % 256 = y.lv.length := by omega
  have h0 : (sealOf o m A y cs).getD 0 (zero o) = nu o y.label := rfl
  have h1 : (sealOf o m A y cs).getD 1 (zero o) = m.x y.label (sealPad o y.vf A 1) := rfl
  have h2 : (sealOf o m A y cs).getD 2 (zero o) = m.x (o.num (y.t.toNat + 2 ^ 64 * y.lv.length : Nat)) (sealPad o y.vf A 2) := rfl
  have h3 : (sealOf o m A y cs).getD 3 (zero o) = m.x y.lz (sealPad o y.vf A 3) := rfl
  have h4 : (sealOf o m A y cs).getD 4 (zero o) = m.x y.mk0 (sealPad o y.vf A 4) := rfl
  have cp : cs.getD i (zero o) = partOf o f (nu o y.label) := by simp [p]
  have e1 : (range y.lv.length).map (fun j => m.x ((sealOf o m A y cs).getD (6 + 3 * j) (zero o)) (sealPad o y.vf A (6 + 3 * j))) = y.lv :=
    (map_congr_left fun j h => by rw [(g j (mem_range.1 h)).2.1, k.x]).trans (range_getD _ _)
  have e2 : (range y.lv.length).map (fun j => m.x ((sealOf o m A y cs).getD (7 + 3 * j) (zero o)) (sealPad o y.vf A (7 + 3 * j))) = y.tags :=
    (map_congr_left fun j h => by rw [(g j (mem_range.1 h)).2.2, k.x]).trans (tg ▸ range_getD _ _)
  have tt : UInt64.ofNat (y.t.toNat + 2 ^ 64 * y.lv.length) = y.t := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat']; omega)
  simp only [tryAt, h0, h1, h2, h3, h4, (g i l).1, cp, k.x, k.nat _ (show y.t.toNat + 2 ^ 64 * y.lv.length < 2 ^ 256 by omega), w, e1, e2, tt, ite_true]
/-- if no earlier place opens (a clash of pads), the reader gives place i -/
theorem open_seal (k : Mask.Law o m) {f i cs} {h : Hd W} {y : Op W} (e : m.post h.memo = sealOf o m (h.As.getLastD (zero o)) y cs) (l : i < y.lv.length)
    (n : y.lv.length < 256) (s : y.lv.length ≤ 2 ^ d) (tg : y.tags.length = y.lv.length) (p : cs[i]? = some (partOf o f (nu o y.label)))
    (no : ∀ j < i, tryAt o m f (h.As.getLastD (zero o)) (m.post h.memo) j = none) : opn o d m f h = some { y with p := i } := by
  obtain ⟨k', e'⟩ := Nat.exists_eq_add_of_lt (show i < 2 ^ d by omega)
  rw [opn, e', show i + k' + 1 = i + (k' + 1) from rfl, range_add, findSome?_append, findSome?_eq_none_iff.2 fun j h => no j (mem_range.1 h), range_succ_eq_map]
  simp [e, try_seal k l n tg p]
/-- THE END. No key of an honest member bad, no tag forged: a payment mined past the host's test on a shown address means that some body y below it spends the seed key and carries the seal, and every honest member pressed on y and finds its card there. -/
theorem found_end (c : Cx o P D) (is : ∀ sd, ∀ x ∈ iss sd, Iss o P D r d KL sd x) (rl : r < 256) {bad Lg Lf} (lg : ∀ x ∈ Lg, x.1.Any o P D d x.2)
    (lf : ∀ x ∈ Lf, x.1.Ok F D d m KL x.2) (H : F.Ok (SgL o d (VerLists bad Lg Lf) D) D lv vs Z M) {sd x en j vf mk0 e pt pk X}
    (h : shw o P Hs d sd x en j vf mk0 e pt = some (pk, X)) (sc : shwC F d sd x vf mk0 e pt ⊆ D ∧ Small x) (mz : z ∈ Z) {k L n g} (lt : k < z.c)
    (ho : hostOk o P X (z.vw k).rt L n g = true) (hc : hostC o P L n g ⊆ D) (n0 : ¬ TagForged o d iss sd x) (n1 : ∀ p ∈ Lg, ¬ TagForged o d iss p.1.sd p.1.c)
    (n2 : ∀ f ∈ Lf, ∀ u, opn o d m (findKey o f.1.sd) f.1.q.hd = some u → ¬ TagForged o d iss f.1.sd (u.card o KL d f.1.sd)) :
    ∃ J, join o P KL r d sd J = some (x, en) ∧ let R := J.fill o P KL sd
      (R.fits d = true ∧ jnC o P d R ⊆ D) ∧ pk = (pakV o ((R.op o P d []).avk o d) ((R.op o P d []).vr o) j).pk o P ∧ ∃ y ∈ Z, y.t < z.t ∧ (∃ a ∈ F.sps y, a.mkk o P = R.mk0 o P d) ∧
      ∀ i s, R.lv[i]? = some (leafOf o KL s R.label) → (DomainTagNumber.kl, [(myLeaf o KL s R.label).1, (myLeaf o KL s R.label).2]) ∈ D → ¬ bad (myLeaf o KL s R.label).1 →
        (∀ f ∈ Lf, (myLeaf o KL f.1.sd R.label).1 = (myLeaf o KL s R.label).1 → f.1.sd = s) →
        (∃ f ∈ Lf, f.1.sd = s ∧ f.1.q.hd = y.b.toHd) ∧ Finds o P d m KL iss s y.b.toHd R i := by
  obtain ⟨_, w⟩ | ⟨_, J, jj, jc, pk, y, my, yt, sp, pl⟩ := found_chain c is rl lg lf H h sc mz lt ho hc
  · exact (n0 w).elim
  · obtain ⟨_, _, jf, _, _, _, nd⟩ := join_ok c.ok jj
    exact ⟨J, jj, ⟨(fill_fits c.ok ..).trans jf, jc⟩, pk, y, my, yt, sp, fun i s l kc nb n3 => (pl i (List.getElem?_eq_some_iff.1 l).1).member c nd l kc nb n1 n2 n3⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.restore
#print axioms LedgerRules.Safe.open_seal
#print axioms LedgerRules.Safe.found_end
