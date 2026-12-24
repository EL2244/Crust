import FlatFormatsFromGateTables
import PinRowChecker
import LayoutCheckers.ProductPositionAssumptions
import LayoutCheckers.CellWitnessSoundness
/-! The table that the verifier reads off a dump, and its gates. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits SampledLists SampledLists.BuiltInstances SampledLists.MaskedFront SampledLists.FlatSoundness Module Finset Polynomial
abbrev Nu (k : ℕ) := Cube k ≃ Fin (2 ^ k)
/-- wires: T[p], and the bits of the virtual table -/
abbrev GG (sel : Bool) := Fin 4096 ⊕ Cube (6 + sel.toNat) × Fin 64
def tz (a : Bool) : Z2 := if a then 1 else 0
/-- what the dump does not fix: bit orders, coin names, pad places, the basis of the closing weights, th -/
structure Aux (E Pp : Type) [Field E] [Algebra Z2 E] (sel : Bool) (l hc : ℕ) where
  n10 : Nu 10
  n6 : Nu 6
  n2 : Nu 2
  nI : Nu l
  nC : Nu hc
  nU : Nu (6 + sel.toNat)
  ns : ℕ
  nm : Nm l 6 ↪ Fin ns × Fin 8
  bX : Fin 64 → E
  ind : LinearIndependent Z2 bX
  th : E
  hth : th ^ 64 = th ^ 4 + th ^ 3 + th + 1
  pQ : Fin 2 → Pp
  pE : ℕ → Fin l → Fin 2 → Pp
  pH : ℕ → Fin 10 → Pp × Pp
  pT : ℕ → Fin 3 → Pp
  pa : Fin (6 + sel.toNat) → Pp × Pp
  pb : Fin hc → Pp × Pp
variable {E Pp : Type} [Field E] [Fintype E] [Algebra Z2 E] [Fintype Pp] [DecidableEq Pp] {sel : Bool} {hc : ℕ}
  (b : ByteArray) (d : Dp) (a : Aux E Pp sel d.NI hc) (Cn : ℕ)
abbrev DG (sel : Bool) := Dual Z2 (GG sel → Z2)
def pr (sel : Bool) (p : ℕ) : DG sel := if h : p < 4096 then .proj (.inl ⟨p, h⟩) else 0
def wb (u z : ℕ) : DG sel := if h : u < 2 ^ (6 + sel.toNat) then .proj (.inr (a.nU.symm ⟨u, h⟩, Fin.ofNat 64 z)) else 0
def bitD (j : ℕ) : DG sel := (∑ i ∈ range 2768, if wd b (d.o + i) = j then wb d a (i / 64) i else 0) +
  if 44 ≤ j / 64 ∧ j / 64 < 71 then wb d a (vwd (j / 64)) j else 0
def xorG {V : Type} [Add V] [Zero V] (t w : ℕ → V) (l c : ℕ) : V :=
  if c = 0 then 0 else if c ≤ 4096 then t (c - 1) else if c ≤ 10496 then w (c - 4097) else
  let x := wd b (d.DG[l]! + c - 10496); let g := fun i => if f3 x i < c then xorG t w l (f3 x i) else 0
  g 0 + g 1 + g 2
def nodeD : ℕ → ℕ → DG sel := xorG b d (pr sel) (bitD b d a)
def gD (l k p : ℕ) : DG sel := nodeD b d a l (dg b d l k p)
/-- the gates of layer l in bit z of o_t -/
def od (sel : Bool) (l t z : ℕ) : DG sel := (if z % 4 = l then pr sel (OP t (z / 4)) else 0) +
  if l = 3 then ∑ i ∈ range 32, if wd b (d.o + 2768 + i) = 64 * t + z then pr sel (3520 + i) else 0 else 0
abbrev HH (E Pp : Type) (d : Dp) (hc : ℕ) := Hd E (Fin d.RD) Pp hc
def cellD (j : ℕ) : Dual E (HH E Pp d hc) := if j = 1024 * Cn then .snd _ _ _ ∘ₗ .snd _ _ _ else
  if h : j / 1024 < 2 ^ hc ∧ j % 1024 < d.RD then .proj (a.nC.symm ⟨_, h.1⟩, ⟨_, h.2⟩) ∘ₗ .fst _ _ _ else 0
def coL (t : T) : Fin 3 → K := ![t.c0, t.c1, t.c2]
def fm (l : Lc) (s : Fin 3) : Dual E (HH E Pp d hc) := (l.map fun e => io a.th (coL e.2 s) • cellD d a Cn e.1).sum
def rowOf (s : ℕ) : ℕ := if s < 32 then s / 8 else s - 28
def ps (u : Cube 10) (i : Fin 3) : ℕ := ppos (a.n10 u + 1024 * i)
def isG (l p : ℕ) : Prop := l = 3 ∧ 3968 ≤ p ∧ p < 4006
instance (l p) : Decidable (isG l p) := by unfold isG; infer_instance
noncomputable def layOf (x : ℕ → K) (l : ℕ) : TL E (GG sel) (HH E Pp d hc) d.NI 6 where
  h := 10
  n := 3
  bp u i := ps d a u i < 3968
  A u i := gD b d a l 0 (ps d a u i) + gD b d a l 3 (ps d a u i)
  B u i := gD b d a l 1 (ps d a u i) + gD b d a l 3 (ps d a u i)
  tg u i := Sum.elim (fun p => if p.1 = ps d a u i then 1 else 0) 0
  C := Sum.elim (fun p => gD b d a l 2 p + gD b d a l 3 p + gD b d a l 4 p) fun w => .proj (.inr w)
  ow j g := ∑ t ∈ range 8, if (a.n6 j : ℕ) = 8 + t / 3 then
    monomial (t % 3) (∑ z ∈ range 64, a.th ^ z * algebraMap Z2 E (od b d sel l t z (Pi.single g 1))) else 0
  how j g := natDegree_sum_le_of_forall_le _ _ fun t _ => by
    split_ifs; exacts [(natDegree_monomial_le _).trans (by omega), by simp]
  ga c u i := if isG l (ps d a u i) then fm d a Cn (G d 0 (ps d a u i - 3968) (a.nI c)) else
    if ps d a u i = 4096 then ![padF (a.pT l i), 0, 0] else 0
  gb c u i := if isG l (ps d a u i) then fm d a Cn (G d 1 (ps d a u i - 3968) (a.nI c)) else 0
  gr u i j := if isG l (ps d a u i) ∧ rowOf (ps d a u i - 3968) = a.n6 j then 1 else 0
  gc c j := ∑ s ∈ range 44, if l = 3 ∧ rowOf s = a.n6 j then fm d a Cn (G d 2 s (a.nI c)) else 0
  pE i j := padF (a.pE l i j)
  pH i := (padF (a.pH l i).1, padF (a.pH l i).2)
  ck u := if 0 < l ∧ (a.n10 u : ℕ) < 384 ∧ ¬ isO (3584 + a.n10 u) ∧ 1 < dg b d (l - 1) 5 (3584 + a.n10 u) then pr sel (3584 + a.n10 u) else 0
  Fm j := if l = 3 then fm d a Cn (G d 3 (a.n2 j) 0) 0 else 0
  pub j := if l = 3 then io a.th (x (a.n2 j)) else 0
lemma lt63 : 63 < 2 ^ (6 + sel.toNat) := by cases sel <;> decide
noncomputable def tabOf (x : ℕ → K) : Tab E (GG sel) (Fin d.RD) (Fin 64) Pp (Fin 64) d.NI hc where
  f := 6
  ns := a.ns
  hu := 6 + sel.toNat
  nm := a.nm
  T := layOf b d a Cn x
  bX := a.bX
  ind := a.ind
  je h i := let p := 64 * (a.n6 h).1 + i.1; if p < 3968 ∧ ¬ isO p ∧ ¬ (3520 ≤ p ∧ p < 3552) then pr sel p else 0
  pQ := a.pQ
  wp := Sum.elim (fun _ => none) some
  u0 := a.nU.symm ⟨63, lt63⟩
  th z := a.th ^ z.1
  kap c u z := if (a.nU u : ℕ) = 63 then 0 else ((d.CN.filter fun x => x.1 % 65536 = (a.nI c).1 ∧ x.1 / 65536 = (a.nU u).1).map
    fun x => tz ((BitVec.ofNat 64 x.2).getLsbD z)).sum
  rf c u s := if (a.nU u : ℕ) = 63 then 0 else ((d.RF.filter fun x => x % 65536 = (a.nI c).1 ∧ x / 65536 % 256 = (a.nU u).1).map
    fun x => if x >>> 24 % 65536 = (a.nC s.1).1 ∧ x >>> 40 = s.2.1 then 1 else 0).sum
  k0 c := by funext z; simp
  r0 c := by funext z; simp
  pa := a.pa
  pb := a.pb
def mk64 (f : Fin 64 → Z2) : K := (BitVec.ofBoolListLE ((List.range 64).map fun z => f (Fin.ofNat 64 z) = 1)).cast (by simp)
/-- the cells as words -/
def cells (β : Cube hc × Fin d.RD → Fin 64 → Z2) (j : ℕ) : K := if j = 1024 * Cn then 1#64 else
  if h : j / 1024 < 2 ^ hc ∧ j % 1024 < d.RD then mk64 (β (a.nC.symm ⟨_, h.1⟩, ⟨_, h.2⟩)) else 0#64

lemma tz_xor : ∀ p q, tz (p ^^ q) = tz p + tz q := by decide
lemma tz_and : ∀ p q, tz (p && q) = tz p * tz q := by decide
lemma tz0 : ∀ p, tz p = 0 ↔ p = false := by decide
lemma tz_dec (P : Prop) [Decidable P] (q) : tz (decide P && q) = if P then tz q else 0 := by split_ifs <;> simp [*, tz]
lemma tz_xr (f : ℕ → Bool) (n) : tz (xr ((List.range n).map f)) = ∑ i ∈ range n, tz (f i) := by
  have : ∀ l : List ℕ, tz (xr (l.map f)) = (l.map fun i => tz (f i)).sum := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.map_cons, List.sum_cons, ← ih, ← tz_xor]; rfl
  exact this _
lemma mk64_bit (f) (z : Fin 64) : tz ((mk64 f).getLsbD z) = f z := by
  have : ∀ y : Z2, tz (decide (y = 1)) = y := by decide
  rw [mk64, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_map, List.getElem?_range z.2, Option.map_some, Option.getD_some, this, Fin.ofNat_val_eq_self]
/-- y holds the table T and the rows W -/
def Mt (W : ℕ → K) (T : ℕ → Bool) (y : GG sel → Z2) : Prop :=
  (∀ p, y (.inl p) = tz (T p)) ∧ ∀ u z, (a.nU u : ℕ) ≠ 63 → y (.inr (u, z)) = tz ((W (a.nU u)).getLsbD z)
section
variable {d a} {W T y} (M : Mt d a W T y)
include M
lemma Mt.pr {p} (h : p < 4096) : pr sel p y = tz (T p) := by rw [LayoutChecks.pr, dif_pos h]; exact M.1 _
lemma Mt.wb {u} (h : u ≠ 63) (z) : wb d a u z y = if u < 2 ^ (6 + sel.toNat) then tz ((W u).getLsbD (z % 64)) else 0 := by
  unfold LayoutChecks.wb; split_ifs with c
  · simpa using M.2 (a.nU.symm ⟨u, c⟩) (Fin.ofNat 64 z) (by simpa)
  · rfl
lemma Mt.bit (j) : bitD b d a j y = tz (bit b d sel W j) := by
  have v : ∀ k < 71, vwd k ≠ 63 ∧ ∀ s : Bool, vwd k < 2 ^ (6 + s.toNat) ↔ s ∨ vwd k < 64 := by decide +kernel
  rw [bitD, LayoutChecks.bit, tz_xor, tz_xr, tz_dec, LinearMap.add_apply, LinearMap.sum_apply]
  refine congrArg₂ _ (sum_congr rfl fun i m => ?_) ?_
  · have := mem_range.1 m; have := lt63 (sel := sel)
    rw [tz_dec]; split_ifs; exacts [(M.wb (by omega) i).trans (if_pos (by omega)), rfl]
  · by_cases c : 44 ≤ j / 64 ∧ j / 64 < 71
    · rw [if_pos c, M.wb (v _ c.2).1]; exact if_congr (by rw [(v _ c.2).2]; tauto) rfl rfl
    · rw [if_neg c, if_neg (by tauto)]; rfl
omit M in
lemma xor_node {V : Type} [Add V] [Zero V] (e : V → Z2) (e0 : e 0 = tz false) (ea : ∀ p q, e (p + q) = e p + e q) {t w : ℕ → V}
    (ht : ∀ p < 4096, e (t p) = tz (T p)) (hw : ∀ j, e (w j) = tz (bit b d sel W j)) (l c) :
    e (xorG b d t w l c) = tz (node b d sel W l T c) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  have k : ∀ n, e (if n < c then xorG b d t w l n else 0) = tz (if n < c then LayoutChecks.node b d sel W l T n else false) := fun n => by
    split_ifs with h; exacts [ih n h, e0]
  rw [xorG, LayoutChecks.node]
  by_cases h0 : c = 0
  · rw [if_pos h0, if_pos h0, e0]
  by_cases h1 : c ≤ 4096
  · rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, ht _ (by omega)]
  by_cases h2 : c ≤ 10496
  · rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1, if_pos h2, if_pos h2, hw]
  rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1, if_neg h2, if_neg h2]
  generalize wd b _ = x
  exact (ea _ _).trans ((congrArg₂ (· + ·) ((ea _ _).trans ((congrArg₂ (· + ·) (k _) (k _)).trans (tz_xor _ _).symm)) (k _)).trans (tz_xor _ _).symm)
lemma Mt.node (l c) : nodeD b d a l c y = tz (node b d sel W l T c) :=
  xor_node b (fun f : DG sel => f y) rfl (fun _ _ => rfl) (fun _ => M.pr) (M.bit b) l c
end
lemma sum_ps {V : Type} [AddCommMonoid V] (f : ℕ → V) : ∑ u, ∑ i, f (ps d a u i) = ∑ e ∈ range 3072, f (ppos e) := by
  rw [sum_comm, ← Fintype.sum_prod_type', show 3072 = 3 * 2 ^ 10 from rfl, ← Fin.sum_univ_eq_sum_range (fun e => f (ppos e)) (3 * 2 ^ 10)]
  exact Fintype.sum_equiv (((Equiv.refl _).prodCongr a.n10).trans finProdFinEquiv) _ _ fun _ => rfl
lemma pp : ∀ e < 3072, ppos e < 4096 → pinv (ppos e) = e := fun e h =>
  of_decide_eq_true (allN_spec (f := fun e => decide (ppos e < 4096 → pinv (ppos e) = e)) (by decide +kernel) e h)
lemma sum_one {V : Type} [AddCommMonoid V] {p} (h : p < 4096) (h1 : pinv p < 3072) (h2 : ppos (pinv p) = p) (v : V) :
    (∑ e ∈ range 3072, if p = ppos e then v else 0) = v := by
  rw [sum_eq_single_of_mem (pinv p) (mem_range.2 h1) fun e m n => if_neg fun z => n (by rw [z, pp e (mem_range.1 m) (z ▸ h)]), if_pos h2.symm]
variable {b d a Cn} (g : gw1 b d = true)
include g
lemma gw {l p} (h : l < 4) (h' : p < 4096) : ((dg b d l 0 p = 0 ∧ dg b d l 1 p = 0 ∧ dg b d l 3 p = 0) ∨
    (p < 3968 ∧ pinv p < 3072 ∧ ppos (pinv p) = p)) ∧ (1 < dg b d l 5 p → 3584 ≤ p ∧ p < 3968) :=
  of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 g l (List.mem_range.2 h)) p (List.mem_range.2 h'))
lemma Mt.step {W y l} (x) (h : l < 4) (M : Mt d a W (low b d sel W l) y) : Mt d a W (low b d sel W (l + 1)) ((layOf b d a Cn x l).ev y) := by
  refine ⟨fun p => ?_, fun u z e => Eq.trans ?_ (M.2 u z e)⟩
  swap
  · simp [TL.ev, layOf]
  simp only [low, tz_xor, tz_and, ← M.node b]
  dsimp only [TL.ev, layOf, Sum.elim_inl]
  refine congrArg₂ (· + ·) ((sum_ps d a fun q => if decide (q < 3968) then (gD b d a l 0 q + gD b d a l 3 q) y * (gD b d a l 1 q + gD b d a l 3 q) y *
    (if p.1 = q then 1 else 0) else 0).trans ?_) rfl
  rcases (gw g h p.2).1 with c | c
  · have z : nodeD b d a l 0 = 0 := by rw [nodeD, xorG, if_pos rfl]
    rw [sum_eq_zero, c.1, c.2.2, z]; · simp
    intro e _
    by_cases k : p.1 = ppos e
    · simp [← k, gD, c, z]
    · simp [k]
  · refine (sum_congr rfl fun e _ => ?_).trans (sum_one p.2 c.2.1 c.2.2 _)
    by_cases k : p.1 = ppos e
    · simp [← k, gD, c.1]
    · simp [k]
omit g in
lemma c0_app (v) (p q : Lc) : (lcv v (p ++ q)).c0 = (lcv v p).c0 ^^^ (lcv v q).c0 := by rw [lcv_append]; rfl
theorem bw_ok (w : wf d Cn sel = true) (x β c) : ∀ l ≤ 4, Mt d a (Wv d Cn (cells d a Cn β) (a.nI c))
    (low b d sel (Wv d Cn (cells d a Cn β) (a.nI c)) l) ((tabOf b d a Cn x).bw β l c)
  | l + 1, h => (bw_ok w x β c l (by omega)).step g x h
  | 0, _ => ⟨fun _ => rfl, fun u z e => by
    obtain ⟨-, -, w3, -, -, w4, -⟩ := of_decide_eq_true w
    have L : ∀ {α : Type} (l : List α) (f : α → ℕ × T) (k : α → Z2), (∀ x ∈ l, k x = tz ((fmul (f x).2 (kT (cells d a Cn β (f x).1))).c0.getLsbD z)) →
        (l.map k).sum = tz ((lcv (cells d a Cn β) (l.map f)).c0.getLsbD z) := fun l f k h => by
      induction l with
      | nil => simp [lcv, T.zero, tz]
      | cons x l ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih fun y m => h y (by simp [m]), h x (by simp), ← tz_xor, ← BitVec.getLsbD_xor]; rfl
    rw [Wv, Wl, c0_app, BitVec.getLsbD_xor, tz_xor, add_comm (tz _)]
    refine congrArg₂ (· + ·) ((if_neg e).trans (L _ _ _ fun x _ => ?_)) (Eq.trans ?_ (L _ _
      (fun x => ∑ s : Cube hc × Fin d.RD, (if x >>> 24 % 65536 = (a.nC s.1).1 ∧ x >>> 40 = s.2.1 then 1 else 0) * β s z) fun x m => ?_))
    · rw [cells, if_pos rfl]; exact congrArg (fun t : T => tz (t.c0.getLsbD z)) (fmul_one (kT _)).symm
    · simp only [tabOf, if_neg e]
      generalize List.filter _ _ = l
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih]
    · have := (of_decide_eq_true (List.all_eq_true.1 w4 x (List.mem_filter.1 m).1)).1
      generalize x >>> 24 % 65536 = p at *
      generalize x >>> 40 = q at *
      have e1 : (1024 * p + q) / 1024 = p := by omega
      have e2 : (1024 * p + q) % 1024 = q := by omega
      rw [one_fmul, cells, if_neg (by omega)]
      simp only [e1, e2, kT]
      split_ifs with k
      · rw [mk64_bit, sum_eq_single (a.nC.symm ⟨p, k.1⟩, ⟨q, k.2⟩)]
        · simp
        · rintro ⟨s, t⟩ - n
          rw [if_neg, zero_mul]
          rintro ⟨rfl, rfl⟩; simp at n
        · simp
      · rw [sum_eq_zero]; · simp [tz]
        intro s _
        rw [if_neg, zero_mul]
        rintro ⟨rfl, rfl⟩; exact k ⟨(a.nC s.1).2, s.2.2⟩⟩
end LayoutChecks
#print axioms LayoutChecks.bw_ok
