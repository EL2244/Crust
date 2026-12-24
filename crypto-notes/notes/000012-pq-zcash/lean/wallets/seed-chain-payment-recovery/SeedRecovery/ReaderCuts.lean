import SeedRecovery.ReaderSync
/-! Cuts: widths from the unit's counts, short and long cuts; the reader's tests on cuts; pieces of a memo. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List Ver
variable {W : Type} [DecidableEq W] (o : Ops W) (X : Ver W)
structure Cut (W : Type) where
  fat : Bool
  (ver dt w u tn ot : W)
  lg : Option (W × W × W)
  deriving DecidableEq
/-- hi k: the top k bits of a tag; lo: its low 24 -/
structure Bits (W : Type) where
  hi : Nat → W → W
  lo : W → W
structure Bits.Law (Z : Bits W) : Prop where
  join : ∀ k ≤ 40, ∀ a b, Z.hi k (X.join a (X.cut 3 b)) = Z.hi k (X.join a (zero o))
  top : ∀ k, 16 ≤ k → ∀ n, X.top (Z.hi k n) = X.top n
variable (Z : Bits W)
def wid (l : List Bool) (fat : Bool) : Nat := min 40 ((l.count fat).log2 + if fat then 12 else 18)
def widO (l : List Bool) : Nat := min 40 (l.length.log2 + 11)
def cutAt (l : List Bool) (lg : Bool) (ρ : Rw W) : Cut W := let w := X.w o ρ; let tg := ρ.e.d.getD ρ.e.n; let f := ρ.e.d.isSome
  ⟨f, X.par, w.1, w.2.1, if f then ρ.e.n else zero o, Z.hi (wid l f) tg, Z.hi (widO l) ρ.e.o, if lg then some (w.2.2, Z.lo tg, Z.lo ρ.e.o) else none⟩
def ky (ρ : Rw W) : W × W × W := ((X.w o ρ).1, (X.w o ρ).2.1, X.top ρ.e.n)
def Cut.ky (c : Cut W) : W × W × W := (c.dt, c.w, X.top (if c.fat then c.u else c.tn))
def isLong (ch : List (List (Body W))) (u k : Nat) (ρ : Rw W) : Bool :=
  2 ≤ ((X.span o ch ((k + 1 - 16) * u) ((k + 1) * u)).map (ky o X)).count (ky o X ρ) || ρ.t / 64 + 1 < ρ.till.toNat / 64
/-- the node's cut of a row of unit k; fl k: the types of ALL cuts of the unit, lg: the long flag -/
def cutG (fl : Nat → List Bool) (lg : Nat → Rw W → Bool) (k : Nat) (ρ : Rw W) : Cut W := cutAt o X Z (fl k) (lg k ρ) ρ
def flOf (ch : List (List (Body W))) (u k : Nat) : List Bool := (X.span o ch (k * u) ((k + 1) * u)).map (·.e.d.isSome)
/-- one version on the chain -/
abbrev cutOf (ch : List (List (Body W))) (u : Nat) := cutG o X Z (flOf o X ch u) (isLong o X ch u)
def Long (ch : List (List (Body W))) (u : Nat) (lg : Nat → Rw W → Bool) : Prop :=
  ∀ k, ∀ ρ ∈ X.span o ch (k * u) ((k + 1) * u), ∀ ρ' ∈ X.span o ch (k * u) ((k + 1) * u), ρ ≠ ρ' → ky o X ρ = ky o X ρ' → lg k ρ = true
def mine (l : List (Cut W)) : List (Cut W) := l.filter (·.ver == X.par)
/-- l is the list of unit k, as far as version X goes; other versions' cuts are free -/
def TrueL (ch : List (List (Body W))) (u : Nat) (fl : Nat → List Bool) (lg : Nat → Rw W → Bool) (k : Nat) (l : List (Cut W)) : Prop :=
  mine X l ~ (X.span o ch (k * u) ((k + 1) * u)).map (cutG o X Z fl lg k) ∧ l.map (·.fat) ~ fl k
def Cut.tst (c : Cut W) (role k : Nat) (key x t : W) (l : W × W → W) : Bool :=
  Z.hi k (X.join (X.cut 5 (X.F o role [key, c.dt, c.w, x])) (zero o)) == t && c.lg.all fun y => Z.lo (X.tag o role key x (c.dt, c.w, y.1)) == l y.2
def Cut.pd (vr : W) (l : List Bool) (c : Cut W) : Bool := c.fat && c.tst o X Z 13 (wid l true) (X.eK o (X.ik o vr) c.u) (zero o) c.tn (·.1)
def Cut.pn (l : List Bool) (k : W) (c : Cut W) : Bool := !c.fat && c.tst o X Z 12 (wid l false) k (zero o) c.tn (·.1)
def Cut.po (vr : W) (l : List Bool) (c : Cut W) : Bool := c.tst o X Z 11 (widO l) (X.chg o vr) (c.ky X).2.2 c.ot (·.2)
def Cut.ws (c : Cut W) : List W := let y := c.lg.getD (zero o, zero o, zero o)
  [o.num c.fat.toNat, o.num c.lg.isSome.toNat, c.ver, c.dt, c.w, c.u, c.tn, c.ot, y.1, y.2.1, y.2.2]
/-- the words of a memo that row r reads: (offset, length) -/
def rngs (c : Nat) (m : List W) (r : Nat) : List (Nat × Nat) := let f (k : Nat) (ns : List Nat) := (((X.sizes o c m).take k).sum + (ns.take r).sum, ns.getD r 0)
  [(0, 1 + c), (((X.sizes o c m).take 4).sum, 2), f 2 (replicate c 2), f 3 ((tys o c m).map (·.toNat)), f 5 (replicate c (1 + X.t)), f 6 ((tys o c m).map (·.toNat * (4 + X.len)))]
variable {o X Z}
theorem ws_inj (num : Safe.NumInj o) : ∀ {l m : List (Cut W)}, l.flatMap (Cut.ws o) = m.flatMap (Cut.ws o) → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, e => by
    simp only [flatMap_cons, Cut.ws, cons_append, nil_append, cons.injEq] at e
    have g : ∀ {x y : Bool}, o.num x.toNat = o.num y.toNat → x = y := fun {x y} e => by
      have := num _ _ (by have := x.toNat_le; omega) (by have := y.toNat_le; omega) e; cases x <;> cases y <;> simp_all
    obtain ⟨e1, e3, e2, e4, e5, e6, e7, e8, e9, ea, eb, e⟩ := e
    have e1 := g e1; have e3 := g e3
    rw [ws_inj num e]; obtain ⟨_, _, _, _, _, _, _, _ | ⟨_, _, _⟩⟩ := a <;> obtain ⟨_, _, _, _, _, _, _, _ | ⟨_, _, _⟩⟩ := b <;> simp_all
variable (L : Z.Law o X)
include L
theorem ky_cut {l lg ρ} : (cutAt o X Z l lg ρ).ky X = ky o X ρ := by
  cases e : ρ.e.d <;> simp [cutAt, Cut.ky, ky, e, L.top _ (show 16 ≤ wid l false by simp only [wid, Bool.false_eq_true, ite_false]; omega)]
/-- whole tags pass on the bits listed -/
theorem cut_pass {l : List Bool} {lg ρ vr} : (X.dOk o vr ρ = true → (cutAt o X Z l lg ρ).pd o X Z vr l = true) ∧
    (X.oOk o vr ρ = true → (cutAt o X Z l lg ρ).po o X Z vr l = true) ∧ ∀ x, X.nOk o x ρ = true → (cutAt o X Z l lg ρ).pn o X Z l x = true := by
  have w : ∀ f, wid l f ≤ 40 := fun f => Nat.min_le_left ..
  have w' : widO l ≤ 40 := Nat.min_le_left ..
  refine ⟨fun h => ?_, fun h => ?_, fun x h => ?_⟩
  · have h := beq_iff_eq.1 h
    generalize g : X.w o ρ = y at h; cases lg <;> simp [Cut.pd, Cut.tst, cutAt, g, h, Ver.tag, L.join _ (w _)]
  · have h := beq_iff_eq.1 h
    rw [Cut.po, ky_cut L]; cases lg <;> simp [Cut.tst, cutAt, ky, h, oT, Ver.tag, L.join _ w']
  · simp only [nOk, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    generalize g : X.w o ρ = y at h; cases lg <;> simp [Cut.pn, Cut.tst, cutAt, g, h.1, h.2, Ver.tag, L.join _ (w _)]
/-- a row fits a listed cut, short or long, only if that is its own cut -/
theorem cut_mt {ch u k ρ ρ' fl lg} (G : Long o X ch u lg) (a : ρ ∈ X.span o ch (k * u) ((k + 1) * u)) (b : ρ' ∈ X.span o ch (k * u) ((k + 1) * u)) :
    cutAt o X Z (fl k) (cutG o X Z fl lg k ρ').lg.isSome ρ = cutG o X Z fl lg k ρ' ↔ cutG o X Z fl lg k ρ = cutG o X Z fl lg k ρ' := by
  have g : ∀ ρ, (cutG o X Z fl lg k ρ).lg.isSome = lg k ρ := fun ρ => by unfold cutG; cases lg k ρ <;> rfl
  refine ⟨fun e => if q : ρ = ρ' then q ▸ rfl else ?_, fun e => by rw [← e, g]; rfl⟩
  have y : ky o X ρ = ky o X ρ' := (ky_cut L).symm.trans ((congrArg _ e).trans (ky_cut L))
  rw [← e, g, cutG, G k ρ a ρ' b q y, G k ρ' b ρ a (Ne.symm q) y.symm]
omit L in
theorem cutAt_perm {l l' : List Bool} (p : l ~ l') {lg ρ} : cutAt o X Z l lg ρ = cutAt o X Z l' lg ρ := by simp only [cutAt, wid, widO, p.count_eq, p.length_eq]
/-- what a true list gives any reader that tests cuts so -/
theorem TrueL.tests {ch u k fl lg l vr} (G : Long o X ch u lg) (T : TrueL o X Z ch u fl lg k l) : ∀ ρ ∈ X.span o ch (k * u) ((k + 1) * u),
    (∀ c ∈ mine X l, (cutAt o X Z (l.map (·.fat)) c.lg.isSome ρ == c) = true ↔ cutG o X Z fl lg k ρ = c) ∧
    (X.dOk o vr ρ = true → (cutG o X Z fl lg k ρ).pd o X Z vr (l.map (·.fat)) = true) ∧ (X.oOk o vr ρ = true → (cutG o X Z fl lg k ρ).po o X Z vr (l.map (·.fat)) = true) ∧
    ∀ x, X.nOk o x ρ = true → (cutG o X Z fl lg k ρ).pn o X Z (l.map (·.fat)) x = true := fun ρ a => by
  refine ⟨fun c b => ?_, by simp only [cutG, ← cutAt_perm T.2]; exact cut_pass L⟩
  obtain ⟨ρ', b', rfl⟩ := mem_map.1 (T.1.subset b)
  simp only [beq_iff_eq, cutAt_perm T.2]; exact cut_mt L G a b'
omit L in
/-- the flag isLong, and any flag above it (keys counted over all versions), is Long -/
theorem long_ok {ch u} {lg : Nat → Rw W → Bool} (h : ∀ k ρ, isLong o X ch u k ρ = true → lg k ρ = true) : Long o X ch u lg := fun k ρ a ρ' b q y => h k ρ <| by
  have s : X.span o ch (k * u) ((k + 1) * u) ⊆ X.span o ch ((k + 1 - 16) * u) ((k + 1) * u) := fun x m => by
    have := Nat.mul_le_mul_right u (show k + 1 - 16 ≤ k by omega); simp only [Ver.span, mem_filter, Bool.and_eq_true, decide_eq_true_eq] at m ⊢; exact ⟨m.1, by omega⟩
  obtain ⟨l, p, s⟩ := subperm_of_subset (l₁ := [ρ, ρ']) (by simpa) (cons_subset.2 ⟨s a, cons_subset.2 ⟨s b, nil_subset _⟩⟩)
  have := (s.map (ky o X)).count_le (ky o X ρ'); rw [(p.map _).count_eq] at this
  have t := Nat.le_trans (show 2 ≤ _ by simp [y]) this
  simp only [isLong, y, t, decide_true, Bool.true_or]
omit L in
/-- cuts of other versions beside this version's -/
theorem trueL_mix {ch u k fl lg} {l m : List (Cut W)} (p : l ~ (X.span o ch (k * u) ((k + 1) * u)).map (cutG o X Z fl lg k) ++ m) (n : ∀ c ∈ m, c.ver ≠ X.par)
    (f : l.map (·.fat) ~ fl k) : TrueL o X Z ch u fl lg k l := by
  refine ⟨(p.filter _).trans ?_, f⟩
  rw [filter_append, filter_eq_nil_iff (l := m) |>.2 (by simpa using n), append_nil, filter_eq_self.2 (by simp [cutG, cutAt])]
omit L
theorem vch_get {α} : ∀ (ns : List Nat) (l : List α) k, (vch ns l).getD k [] = (l.drop (ns.take k).sum).take (ns.getD k 0)
  | [], _, _ => by simp [vch]
  | _ :: _, _, 0 => by simp [vch]
  | n :: r, l, k + 1 => by simpa [vch] using vch_get r (l.drop n) k
theorem chunks_get {α} {C} : ∀ {n} {l : List α} {j x}, (chunks C n l)[j]? = some x ↔ j < n ∧ x = (l.drop (j * C)).take C
  | 0, _, _, _ => by simp [chunks]
  | _ + 1, _, 0, _ => by simp [chunks, eq_comm]
  | n + 1, l, j + 1, _ => by simp [chunks, chunks_get (n := n), Nat.succ_mul, Nat.add_comm]
theorem tys_eq {c} {m m' : List W} (h : ∀ i < 1 + c, m[0 + i]? = m'[0 + i]?) : tys o c m = tys o c m' := by
  unfold tys; congr 1; refine ext_getElem? fun i => ?_
  simp only [getElem?_take, getElem?_drop]; split; simpa using h (1 + i) (by omega); rfl
/-- a row reads only these words -/
theorem rngs_eq {c r} {m m' : List W} (n : m.length = m'.length) (h : ∀ y ∈ rngs o X c m r, ∀ i < y.2, m[y.1 + i]? = m'[y.1 + i]?) :
    X.shape o c m = X.shape o c m' ∧ X.ent o c m r = X.ent o c m' r ∧ X.seg o c m 4 = X.seg o c m' 4 := by
  simp only [rngs, forall_mem_cons] at h
  obtain ⟨h0, h4, h2, h3, h5, h6, _⟩ := h
  have t := tys_eq (o := o) h0; have s : X.sizes o c m = X.sizes o c m' := by simp only [sizes, t]
  have g : ∀ {a b n k}, (∀ i < k, m[a + b + i]? = m'[a + b + i]?) → (((m.drop a).take n).drop b).take k = (((m'.drop a).take n).drop b).take k := fun h => ext_getElem? fun i => by
    simp only [getElem?_take, getElem?_drop, ← Nat.add_assoc]; split; split; exact h i ‹_›; rfl; rfl
  refine ⟨by simp only [shape, head?_eq_getElem?, n, s, show m[0]? = m'[0]? from h0 0 (by omega)], ?_, ?_⟩
  · simp only [ent, tg, seg, vch_get, ← s, ← t, g h2, g h3, g h5, g h6]
  · simp only [seg, vch_get, ← s]; refine ext_getElem? fun i => ?_
    simp only [getElem?_take, getElem?_drop]; split; exact h4 i ‹_›; rfl
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.cut_mt
#print axioms LedgerRules.ChainCircuits.SeedWallet.rngs_eq
