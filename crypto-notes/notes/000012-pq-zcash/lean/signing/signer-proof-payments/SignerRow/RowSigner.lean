import SignerRow.Blake3KeyHiding
import SignerRow.RowOnBlake3
/-! The row's signer on BLAKE3 calls meets Sgn.OK at 2^-384. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding PT SlotPrograms CompiledCircuits.BlakeRowVerifier TowerField
attribute [local irreducible] instFintypeQ fK fD
variable {α : Type}
theorem colH_at {K M C Qq S} [Field K] (F : Fr K M C) (B : PC K Qq M C S) (d x) {i} (h : i < B.w) : (F.colH B d x).getD i 0 = (cmb B.B B.k (F.tb d i)).eval x := (gd_vec _ (by omega)).trans (by rw [if_pos h])
variable (co : List (List Q) → Cell → OP In Ent Cell)
/-- the prover's tree; after each message the program co (steps, nonce search) turns the last cell into the next -/
def plO : PT Q Cell α → List (List Q) → Cell → OP In Ent (Option (List (List Q) × α))
  | .ret a, h, _ => .ret (some (h, a))
  | .abort, _, _ => .ret none
  | .send m k, h, c => (co (h ++ [m]) c).bind (plO k (h ++ [m]))
  | .coin k, h, c => plO (k c) h c
/-- the cell after the messages h; co [] hashes nodes and cap -/
def stg (f : In → Ent) (h : List (List Q)) : Cell := (h.foldl (fun a m => (a.1 ++ [m], (co (a.1 ++ [m]) a.2).run f)) ([], (co [] default).run f)).2
theorem stg_nil (f) : (co [] default).run f = stg co f [] := rfl
theorem plO_run (f) (p : PT Q Cell α) : ∀ h, (plO co p h (stg co f h)).run f = play (stg co f) p h := by
  have : ∀ (h : List (List Q)) (a : _ × Cell), (h.foldl (fun a m => (a.1 ++ [m], (co (a.1 ++ [m]) a.2).run f)) a).1 = a.1 ++ h := fun h => by induction h <;> simp [*]
  induction p with
  | ret | abort => exact fun _ => rfl
  | coin k ih => exact fun h => ih _ h
  | send m k ih => exact fun h => (run_bnd ..).trans (.trans (by rw [stg, stg, List.foldl_append, List.foldl_cons, this]; rfl) (ih _))
theorem plO_log {f} {φ : Ent → Prop} (k : ∀ v ≠ [], ∀ c D, ∀ e ∈ ro.log f (co v c) D, e ∈ D ∨ φ e) (p : PT Q Cell α) : ∀ h c D, ∀ e ∈ ro.log f (plO co p h c) D, e ∈ D ∨ φ e := by
  induction p with
  | ret | abort => exact fun _ _ _ _ => .inl
  | coin _ ih => exact fun _ _ => ih _ _ _
  | send m _ ih => intro h c D e x; rw [plO, Ideal.log_bnd] at x; exact (ih _ _ _ e x).elim (k _ (by simp) _ _ e) .inr
theorem plO_pub (k : ∀ h c, Pub (co h c)) (p : PT Q Cell α) : ∀ h c, Pub (plO co p h c) := by
  induction p with
  | ret | abort => exact fun _ _ => .ret
  | coin _ ih => exact fun _ _ => ih _ _ _
  | send _ _ ih => exact fun _ _ => (k _ _).bind (ih _)
/-- the public calls: no column, no mask, and after the first message no node that co [] did not hash -/
def Calls : Prop := (∀ v c, Pub (co v c)) ∧ ∀ f, ∀ v ≠ [], ∀ c D, ∀ e ∈ ro.log f (co v c) D, e ∈ D ∨ kind e.1 ≠ 3 ∨ e ∈ ro.log f (co [] default) ∅
theorem flat_at {n} : ∀ {t} (f : Fin t → List Q), (∀ j, (f j).length = n) → ∀ j : Fin t, ((List.ofFn f).flatten.drop (j * n)).take n = f j
  | t + 1, f, h, j => by
    rw [List.ofFn_succ, List.flatten_cons]
    cases j using Fin.cases with
    | zero => simp [← h 0]
    | succ j => rw [Fin.val_succ, Nat.succ_mul, add_comm, ← List.drop_drop, List.drop_left' (h 0), flat_at _ (fun _ => h _)]
theorem pr_inst {C : Type} (a b : Fintype C) (p : C → Prop) : @pr C a p = @pr C b p := Subsingleton.elim a b ▸ rfl
theorem one {X : Type} [Fintype X] (y : X) {n} (l : 2 ^ n ≤ Fintype.card X) : pr (· = y) ≤ 1 / 2 ^ n := by
  rw [pr_eq, av, sum_ite_eq' univ y, if_pos (mem_univ _)]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l)
theorem some_of {n k} (f : Fin k → Fin n) (i : f.Injective) (y : Fin k → Q) : pr (fun v : Fin n → Q => v ∘ f = y) ≤ 1 / 2 ^ (128 * k) :=
  le_of_eq_of_le (by convert unif_add (fun v : Fin n → Q => v ∘ f) (fun _ _ => rfl) i.surjective_comp_right (· = y)) (one y (by rw [Fintype.card_fun, card_Q, Fintype.card_fin, ← pow_mul]))
/-- kind, number, index or nonce; chaining value; block -/
def pnt (k n i : ℕ) (v : Leaf.Dg) (w : Out) : In := (.ofNat 64 (tg k (n % 256) (i % 2 ^ 32)), v, w)
theorem pnt_tag {k} (l : k < 16) (n i v w) : (pnt k n i v w).1.toNat = tg k (n % 256) (i % 2 ^ 32) ∧ kind (pnt k n i v w) = k := by simp only [kind, kd, pnt, tg, BitVec.toNat_ofNat]; omega
abbrev Om (c : Par) := (FF c []).Om (CC c [])
abbrev Cl (c : Par) := Fin (c.s.t * 2 ^ c.s.d)
abbrev Pl (c : Par) := Fin c.s.t → Fin (2 ^ c.s.d)
/-- F = the key's image; u = the public words after the label; y = witness words; nu = the public half block of the mask calls; dec = masks read off M + 1 calls; co = all public calls -/
structure Dev (c : Par) (Key Tk Rq : Type) (M : ℕ) where
  F : Key → Tk
  lab : Rq → Leaf.Dg
  u : Tk → Rq → List K
  y : Key → Rq → ℕ → K
  nu : Rq → Leaf.Dg
  dec : (Fin (M + 1) → Out) → Om c
  co : List K → (Cl c → Leaf.Dg) → List (List Q) → Cell → OP In Ent Cell
namespace Dev
variable {c : Par} {Key Tk Rq : Type} {M : ℕ} (d : Dev c Key Tk Rq M)
/-- released: all messages with the opened columns and the places (none = a refusal), and the digests of ALL columns -/
abbrev Rl (c : Par) := Option (List (List Q) × Pl c) × (Cl c → Leaf.Dg)
def x (e : Tk) (r : Rq) : List K := (d.lab r).l ++ d.u e r
noncomputable def hd (a : Key) (r : Rq) (ω : Om c) : Fr.Hd Q := let x := d.x (d.F a) r; (FF c x).mask (C := CC c x) (sym (d.y a r)) ω
noncomputable def tree (a : Key) (r : Rq) (ω : Om c) : PT Q Cell (Pl c) := let x := d.x (d.F a) r; (FF c x).gp ((FF c x).hon (CC c x) (d.hd a r ω))
noncomputable def col (a : Key) (r : Rq) (ω : Om c) (j : ℕ) : List Q := let x := d.x (d.F a) r; (FF c x).colH (CC c x) (d.hd a r ω) (TowerProofs.om eQ.cb j)
/-- THE SIGNER: masks on a fresh 64-byte secret, two calls a column, then the honest prover -/
noncomputable def sgn : Sgn Key Rq (Rl c) (fun _ => Fin (M + 1)) (fun _ => Cl c) (Leaf.Dg × Leaf.Dg) where
  lab := d.lab
  ix _ j := j
  mp r k i := pnt 5 0 i k.1 (k.2, d.nu r)
  cb a r g j := let l := d.col a r (d.dec g) j; (blk l 0, blk l 4)
  pub a r g h := let h := fun j => (h j).1; let o := d.co (d.x (d.F a) r) h; ((o [] default).bind (plO o (d.tree a r (d.dec g)) [])).bind fun v => .ret (v, h)
noncomputable def sim (f : ro.Ω) (x : List K) (h : Cl c → Leaf.Dg) (τ : (FF c []).Tp (CC c [])) : Option (List (List Q) × Pl c) := play (stg (d.co x h) (ro.ans f)) ((FF c x).gp ((FF c x).sim (C := CC c x) τ)) []
structure OK : Prop where
  rel : ∀ a r, c.P.Holds (d.y a r) fun n => (d.u (d.F a) r).getD n 0
  dec : Unif d.dec
  co : ∀ x h, Calls (d.co x h)
  num : c.ok = true ∧ c.hz = true ∧ M < 2 ^ 31
variable (c M) in
def nm (z : In) : Fin (M + 1) ⊕ Cl c ⊕ Cl c := let i := z.1.toNat % 2 ^ 32; if h : kind z = 2 ∧ i < c.s.t * 2 ^ c.s.d then .inr (if z.1.toNat / 2 ^ 32 % 256 = 0 then .inl ⟨i, h.2⟩ else .inr ⟨i, h.2⟩) else .inl (.ofNat _ i)
def opn (l : Rl c) (j : Cl c) : Prop := ∃ v u, l.1 = some v ∧ finProdFinEquiv (u, v.2 u) = j
noncomputable def shown (l : Rl c) (j : Cl c) : Out × Out := let v := (((l.1.elim [] (·.1)).getLastD []).drop (j / 2 ^ c.s.d * (c.s.w + 3))).take (c.s.w + 3); (blk v 0, blk v 4)
noncomputable def us (a : Key) (r : Rq) (ω : Om c) (j : ℕ) (i : Fin (c.s.w + 1)) : Q := (cmb XP c.s.K0 ((FF c (d.x (d.F a) r)).tb (d.hd a r ω) i)).eval (TowerProofs.om eQ.cb j)
attribute [local irreducible] Fr.gp Fr.colH blk Fr.hon Fr.mask Fr.sim cmb play stg
theorem nm_mask (m : M < 2 ^ 31) (i : Fin (M + 1)) (v w) : kind (pnt 5 0 i v w) = 5 ∧ nm c M (pnt 5 0 i v w) = .inl i := have t := pnt_tag (k := 5) (by omega) 0 i v w
  ⟨t.2, (dif_neg fun x => absurd (t.2.symm.trans x.1) (by omega)).trans (congrArg _ (Fin.ext (by have := i.2; rw [t.1, show tg 5 _ _ % 2 ^ 32 = i by unfold tg; omega]; exact Nat.mod_eq_of_lt this)))⟩
variable {d} (k : d.OK)
include k
theorem vw_eq (f a r g h) : d.sgn.vw f a r g h = let h := fun j => (h j).1; let o := d.co (d.x (d.F a) r) h; ((play (stg o (ro.ans f)) (d.tree a r (d.dec g)) [], h), {e ∈ ro.log f (o [] default) ∅ | kind e.1 = 3}) := by
  dsimp only [Sgn.vw, sgn]
  rw [run_bnd, run_bnd, stg_nil, plO_run, Ideal.log_bnd, Ideal.log_bnd, Ideal.log, OP.run]
  exact congrArg _ (Finset.ext fun e => by rw [mem_filter, mem_filter]; exact and_congr_left fun x => ⟨fun m => (plO_log _ ((k.co ..).2 f) _ _ _ _ e m).elim id (·.resolve_left (· x)), fun m => Ideal.sub_log _ _ _ _ m⟩)
theorem rel' (a r) : c.P.Holds (d.y a r) fun n => (d.x (d.F a) r).getD (4 + n) 0 := (funext fun n => by rw [add_comm]; rfl : (fun n => (d.u (d.F a) r).getD n 0) = fun n => (d.x (d.F a) r).getD (4 + n) 0) ▸ k.rel a r
attribute [local irreducible] pr
/-- beside any release or refusal a shut column is uniform -/
theorem beside (f a r h v) (j : Cl c) (n : ¬ opn (v, h) j) (Z : _ → Prop) : let S := stg (d.co (d.x (d.F a) r) h) (ro.ans f)
    pr (fun g => play S (d.tree a r (d.dec g)) [] = v ∧ Z (d.us a r (d.dec g) j)) = v.elim (pr fun g => play S (d.tree a r (d.dec g)) [] = none) (fun v => pr (d.sim f (d.x (d.F a) r) h · = some v)) * pr Z := by
  have o := ho k.num.1 k.num.2.1 (d.x (d.F a) r); have y := holds k.num.1 k.num.2.1 _ (rel' k a r)
  refine (k.dec.pr fun ω => play _ (d.tree a r ω) [] = v ∧ Z (d.us a r ω j)).trans ?_
  cases v with
  | some v => exact (pr_inst ..).trans ((Fr.hide o y _ v.1 v.2 (x0 := j) (fun u x => n ⟨v, u, rfl, x⟩) Z).trans (congrArg₂ _ (pr_inst ..) (pr_inst ..)))
  | none => exact ((pr_inst ..).trans (Fr.stop_col o y (shut k.num.1 k.num.2.1) _ j Z)).trans (congrArg₂ _ ((pr_inst ..).trans (k.dec.pr fun ω => play _ (d.tree a r ω) [] = none).symm) (pr_inst ..))
/-- the law of the release reads no witness -/
theorem law (f a r h) (G : _ → ℝ) : (av fun g => G (play (stg (d.co (d.x (d.F a) r) h) (ro.ans f)) (d.tree a r (d.dec g)) [])) = av fun τ => G (d.sim f (d.x (d.F a) r) h τ) := by
  have : Nonempty ((FF c []).Tp (CC c [])) := ⟨(0, 0, 0, 0, 0, 0, 0)⟩
  refine av_law none (fun | none, n => (n rfl).elim | some v, _ => ?_) G
  obtain ⟨j, y⟩ : ∃ j, ∀ u, finProdFinEquiv (u, v.2 u) ≠ j := by
    by_contra n; push Not at n
    exact (Fintype.card_le_of_surjective (α := Fin c.s.t) (β := Cl c) _ n).not_gt (by simpa using shut k.num.1 k.num.2.1)
  have e := beside k f a r h (some v) j (by rintro ⟨_, u, ⟨⟩, x⟩; exact y u x) fun _ => True
  rw [show pr (fun _ : Fin (c.s.w + 1) → Q => True) = 1 by rw [pr_eq]; simp [av_const]] at e; simpa only [and_true, mul_one, Option.elim] using e
variable [Fintype Key] [Nonempty Key] [Fintype Tk]
theorem sgn_ok : d.sgn.OK d.F (fun _ => nm c M) (fun _ => opn) (fun _ => shown) (1 / 2 ^ 384) (M + 1 + 2 * (c.s.t * 2 ^ c.s.d)) := by
  obtain ⟨o, z, m⟩ := k.num
  have N := Par.N o; have w4 := (of_decide_eq_true z).2.2.1
  let f1 : Fin 3 → Fin (c.s.w + 1) := Fin.castLE (by omega); let f2 : Fin 1 → Fin (c.s.w + 1) := fun _ => ⟨4, by omega⟩
  have s1 : ∀ {a r g j u}, (d.sgn.cb a r g j).1 = u → d.us a r (d.dec g) j ∘ f1 = fun i => eQ.dK (ol u) i.1 := by
    rintro a r g j _ rfl; funext i; exact ((dK_blk _ 0 i (by omega)).trans ((congrArg _ (zero_add _)).trans (colH_at _ (CC c _) _ _ (show i.1 < c.s.w + 2 by omega)))).symm
  have s2 : ∀ {a r g j u}, (d.sgn.cb a r g j).2 = u → d.us a r (d.dec g) j ∘ f2 = fun _ => eQ.dK (ol u) 0 := by
    rintro a r g j _ rfl; funext i; exact ((dK_blk _ 4 0 (by omega)).trans (colH_at _ (CC c _) _ _ (show 4 < c.s.w + 2 by omega))).symm
  have b1 := some_of f1 (Fin.castLE_injective _); have b2 := fun y => (some_of f2 (fun _ _ _ => Subsingleton.elim ..) y).trans_eq (show _ = 2 ^ 256 * (1 / 2 ^ 384 : ℝ) by rw [show 384 = 256 + 128 * 1 from rfl, pow_add]; generalize 256 = b; field_simp)
  have u : ∀ a r j (Z : _ → Prop), pr (fun g => Z (d.us a r (d.dec g) j)) = pr Z := fun a r j Z => (k.dec.pr fun ω => Z (d.us a r ω j)).trans ((pr_inst ..).trans (((Fr.col_unif (W := sym (d.y a r)) (ho o z (d.x (d.F a) r)) _).pr Z).trans (pr_inst ..)))
  refine ⟨fun _ => by simp [two_mul], fun r u i => nm_mask m .., fun r b u j => ?_, fun a r g h => (((k.co ..).1 _ _).bind (plO_pub _ (k.co ..).1 _ _)).bind fun _ => .ret, fun r i u => ?_,
    fun a r j y => ⟨(pr_mono fun g => s1).trans ((u a r j (· ∘ f1 = _)).trans_le (b1 _)), (pr_mono fun g => s2).trans ((u a r j (· ∘ f2 = _)).trans_le (b2 _))⟩, fun f a r g h j ⟨v, u, e, x⟩ => ?_, fun f a r h ⟨⟨v, h'⟩, L⟩ j u n => ?_, fun f a b r h e G => ?_⟩
  · have t : ∀ b < 2, ∀ (j : Cl c) v w, nm c M (colP b j v w) = .inr (if b = 0 then .inl j else .inr j) := fun b l j v w => by
      have e : (colP b j v w).1.toNat % 2 ^ 32 = j ∧ (colP b j v w).1.toNat / 2 ^ 32 % 256 = b := by have := j.2; simp only [colP, tg, BitVec.toNat_ofNat]; omega
      simp only [nm, e, (colP_is l ..).1, j.2, and_self, dif_pos]
    cases j; exacts [t 0 two_pos .., t 1 one_lt_two ..]
  · exact (pr_mono fun x e => e ▸ rfl).trans (one (u.2.1, u.2.2.1) (by rw [Fintype.card_prod, cD, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)))
  · rw [shown, e]; rw [vw_eq k] at e
    obtain ⟨v', e⟩ := Fr.last_hon (v := v.1) (q := v.2) e
    subst x
    rw [Option.elim, e, List.getLastD_concat, show (finProdFinEquiv (u, v.2 u)).1 / 2 ^ c.s.d = u from (Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)).trans (by rw [Nat.div_eq_of_lt (v.2 u).2, zero_add])]
    refine congrArg (fun l => (blk l 0, blk l 4)) (.symm (.trans (flat_at (t := c.s.t) _ (fun _ => ?_) u) rfl))
    unfold Fr.colH; simp [vec]; rfl
  · simp only [vw_eq k, Prod.mk.injEq, and_assoc]; generalize (fun j => (h j).1) = h
    by_cases y : h = h' ∧ {e ∈ ro.log f (d.co (d.x (d.F a) r) h [] default) ∅ | kind e.1 = 3} = L; swap
    · simp [← and_assoc (a := h = h'), eq_false y, pr_false]
    have g := fun Z => (beside k f a r h v j n Z).trans (mul_comm ..); have t := g fun _ => True
    rw [show pr (fun _ : Fin (c.s.w + 1) → Q => True) = 1 by rw [pr_eq]; simp [av_const], one_mul] at t; rw [← t] at g; rw [eq_true y]
    exact ⟨(pr_mono fun g x => And.intro x.1 (s1 x.2.2.2)).trans ((g (· ∘ f1 = _)).trans_le (mul_le_mul_of_nonneg_right (b1 _) (pr_nonneg _))), (pr_mono fun g x => And.intro x.1 (s2 x.2.2.2)).trans ((g (· ∘ f2 = _)).trans_le (mul_le_mul_of_nonneg_right (b2 _) (pr_nonneg _)))⟩
  · simp only [vw_eq k]; rw [law k f a r _ fun v => G ((v, _), _), law k f b r _ fun v => G ((v, _), _), e]
#print axioms sgn_ok
end Dev
end TowerProofs.SqueezeOracle
