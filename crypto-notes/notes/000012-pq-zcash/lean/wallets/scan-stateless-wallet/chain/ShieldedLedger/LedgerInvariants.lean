import ShieldedLedger.CellTiling
/-! Ledger invariants of consensus with the native set, all rules on. -/
namespace ShieldedLedgerModel
open Tm

/-! ## one nullifier per leaf -/
theorem valOf_lam (alg : Nat) (o : Opening) : valOf (o.lam alg) = o.val := rfl
/-- a leaf has one opening (and one alg) -/
theorem lam_inj {g g' : Nat} {o o' : Opening} (h : o.lam g = o'.lam g') : g = g' ∧ o = o' := by
  cases o; cases o'
  simp only [Opening.lam, Opening.cm, Opening.pk, Opening.pol, leafT, cmT, pkT, owT, polT,
    Tm.H.injEq, Tm.p.injEq, Tm.n.injEq, true_and] at h
  simp only [Opening.mk.injEq]
  simp [h]
theorem nf_unique {g g' : Nat} {o o' : Opening} (h : o.lam g = o'.lam g') :
    o.nf g = o'.nf g' ∧ o.val = o'.val ∧ o.t = o'.t ∧ o.kr = o'.kr ∧ o.nk = o'.nk ∧ o.bl = o'.bl ∧ g = g' := by
  obtain ⟨rfl, rfl⟩ := lam_inj h; simp
theorem nf_inj {g g' : Nat} {o o' : Opening} (h : o.nf g = o'.nf g') : o.lam g = o'.lam g' :=
  congrArg lamOf h
theorem lam_ne_empty (g : Nat) (o : Opening) : o.lam g ≠ emptyT := by
  simp [Opening.lam, leafT, emptyT]

/-! ## note tree -/
theorem noteAt_tree (f : Nat → Tm) : ∀ (d o k : Nat),
    noteAt d k (noteTree d f o) = if k < 3^d then some (f (o + k)) else none
  | 0, o, k => by
    by_cases h : k = 0 <;> simp [noteAt, noteTree, h]
  | d+1, o, k => by
    have e : 3^(d+1) = 3 * 3^d := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [noteAt, noteTree, ite_true, noteAt_tree f d, e]
    generalize 3^d = q
    by_cases h1 : k < q
    · have : k < 3 * q := by omega
      simp [h1, this]
    · by_cases h2 : k < 2 * q
      · have a1 : k < 3 * q := by omega
        have a2 : k - q < q := by omega
        have a3 : o + q + (k - q) = o + k := by omega
        simp [h1, h2, a1, a2, a3]
      · have a3 : o + 2 * q + (k - 2 * q) = o + k := by omega
        by_cases a1 : k < 3 * q
        · have a2 : k - 2 * q < q := by omega
          simp [h1, h2, a1, a2, a3]
        · have a2 : ¬ k - 2 * q < q := by omega
          simp [h1, h2, a1, a2]
theorem noteAt_sound {f d k x} (h : noteAt d k (noteTree d f 0) = some x) : x = f k := by
  rw [noteAt_tree] at h; split at h <;> simp at h; exact h.symm
theorem noteAt_complete {f d k} (h : k < 3^d) : noteAt d k (noteTree d f 0) = some (f k) := by
  rw [noteAt_tree]; simp [h]
theorem lay_sound {d k x} {lay : List Tm} (h : noteAt d k (noteTree d (lay.getD · emptyT) 0) = some x) :
    x ∈ lay ∨ x = emptyT := by
  have := noteAt_sound h
  by_cases hk : k < lay.length
  · left; simp [List.getD, hk] at this; exact this ▸ List.getElem_mem hk
  · right; simpa [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)] using this
theorem lay_complete {d x} {lay : List Tm} (hl : lay.length ≤ 3^d) (hx : x ∈ lay) :
    ∃ k, noteAt d k (noteTree d (lay.getD · emptyT) 0) = some x := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact ⟨k, by rw [noteAt_complete (by omega)]; simp [List.getD, hk]⟩

/-! ## list lemmas -/
def sumV (l : List Tm) : Nat := (l.map valOf).sum
@[simp] theorem sumV_nil : sumV [] = 0 := rfl
@[simp] theorem sumV_cons (x l) : sumV (x :: l) = valOf x + sumV l := by simp [sumV]
@[simp] theorem sumV_append (l l') : sumV (l ++ l') = sumV l + sumV l' := by simp [sumV]

theorem sumV_drop (x : Tm) : ∀ (L : List Tm), L.Nodup → (valOf x = 0 ∨ x ∈ L) →
    sumV L = sumV (L.filter (· ≠ x)) + valOf x
  | [], _, h => by simpa using h.elim Eq.symm (by simp)
  | y :: L, hn, h => by
    rw [List.nodup_cons] at hn
    by_cases e : y = x
    · subst e
      have : L.filter (· ≠ y) = L := List.filter_eq_self.2 fun b hb => by
        simp; exact fun e => hn.1 (e ▸ hb)
      rw [List.filter_cons_of_neg (by simp), this]; simp; omega
    · have := sumV_drop x L hn.2 (h.imp id fun h => by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h)
      rw [List.filter_cons_of_pos (by simpa using e)]
      simp only [sumV_cons]; omega
theorem sumV_split : ∀ (S L : List Tm), L.Nodup → S.Nodup → (∀ x ∈ S, valOf x = 0 ∨ x ∈ L) →
    sumV L = sumV (L.filter fun l => l ∉ S) + sumV S
  | [], L, _, _, _ => by simp [List.filter_eq_self.2]
  | x :: S, L, hL, hS, h => by
    rw [List.nodup_cons] at hS
    have h1 := sumV_drop x L hL (h x (by simp))
    have h2 := sumV_split S (L.filter (· ≠ x)) (hL.filter _) hS.2 fun y hy =>
      (h y (by simp [hy])).imp id fun hm => by
        simp [hm]; exact fun e => hS.1 (e ▸ hy)
    have h3 : (L.filter (· ≠ x)).filter (fun l => l ∉ S) = L.filter fun l => l ∉ x :: S := by
      rw [List.filter_filter]; congr 1; funext l; simp [Bool.and_comm]
    rw [h3] at h2; simp only [sumV_cons]; omega
theorem nodup_map_on {α β} {f : α → β} {l : List α} (hn : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun hx hy ne e => ne (h _ hx _ hy e)) hn
theorem nodup_of_map {α β} (f : α → β) {l : List α} (hn : (l.map f).Nodup) : l.Nodup := by
  rw [List.Nodup, List.pairwise_map] at hn
  exact hn.imp fun ne e => ne (congrArg f e)
theorem nodup_of_flatMap {α β γ} {f : α → List β} {g : α → γ} (hg : ∀ x y, g x = g y → f x = f y) :
    ∀ l : List α, (l.flatMap f).Nodup → (∀ x ∈ l, f x ≠ []) → (l.map g).Nodup
  | [], _, _ => by simp
  | x :: l, hn, h => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_of_flatMap hg l hn.2.1 fun y hy => h y (by simp [hy])⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (h x (by simp))
    exact hn.2.2 b hb b (List.mem_flatMap.2 ⟨y, hy, hg _ _ e ▸ hb⟩) rfl

/-! ## new leaves -/
def rhoOf : Tm → Tm | H .leaf (H .cm (_ ∥ _ ∥ r ∥ _) ∥ _) => r | _ => z
/-- every leaf is proved with a filed rho, or a mint of a closed block -/
def Shape (filed : List Tm) (t : Nat) (l : Tm) : Prop :=
  (∃ c amt, l = leafT c 0 amt 0 0 ∧ rhoOf l ∈ filed) ∨ (∃ c mu h j, l = leafT c 1 mu h j ∧ h < t)

theorem tail_facts {E P} : ∀ l : List Act, (∀ x ∈ l, Local E P x) →
    ((l.map (·.cm)).map (leafT · 0 0 0 0)).map rhoOf = l.map (·.nf) ∧
    sumV ((l.map (·.cm)).map (leafT · 0 0 0 0)) = (l.map (·.v')).sum ∧
    sumV ((l.map (·.nf)).map lamOf) = (l.map (·.o.val)).sum
  | [], _ => by simp
  | x :: l, h => by
    have ih := tail_facts l fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    simp only [List.map_cons, sumV_cons, List.sum_cons, ih.1, ih.2.1, ih.2.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [hx.cm]; rfl
    · rw [hx.cm]; rfl
    · rw [hx.nf]; rfl
theorem out_facts {E P acts} (F : TxFacts E P acts) :
    (outLeaves P.phi (acts.map (·.cm))).map rhoOf = acts.map (·.nf) ∧
    sumV (outLeaves P.phi (acts.map (·.cm))) + P.phi = (acts.map (·.v')).sum ∧
    ∀ l ∈ outLeaves P.phi (acts.map (·.cm)), ∃ c amt, l = leafT c 0 amt 0 0 := by
  obtain ⟨sc, T⟩ := F.tile
  have fee := T.fee
  cases acts with
  | nil => exact absurd rfl F.ne
  | cons x l =>
    have ih := tail_facts l fun y hy => F.loc y (by simp [hy])
    have hx := F.loc x (by simp)
    simp only [List.map_cons, outLeaves, sumV_cons, List.sum_cons, ih.1, ih.2.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hx.cm]; rfl
    · have : valOf (leafT x.cm 0 P.phi 0 0) = x.v' - P.phi := by rw [hx.cm]; rfl
      simp at fee; omega
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, _, rfl⟩
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hy; exact ⟨_, _, rfl⟩
theorem mint_facts (t : Nat) : ∀ (l : List (Nat × Tm)) (j : Nat),
    (mintLeaves {} t j l).Nodup ∧ sumV (mintLeaves {} t j l) = (l.map (·.1)).sum ∧
    ∀ x ∈ mintLeaves {} t j l, ∃ c mu k, x = leafT c 1 mu t k ∧ j ≤ k
  | [], _ => by simp [mintLeaves]
  | (mu, c) :: l, j => by
    obtain ⟨h1, h2, h3⟩ := mint_facts t l (j+1)
    simp only [mintLeaves, ite_true, List.nodup_cons, sumV_cons, h2, List.map_cons, List.sum_cons]
    refine ⟨⟨fun hm => ?_, h1⟩, rfl, fun x hx => ?_⟩
    · obtain ⟨c', mu', k, e, hk⟩ := h3 _ hm
      simp [leafT] at e; omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, _, _, rfl, Nat.le_refl _⟩
      · obtain ⟨c', mu', k, e, hk⟩ := h3 _ hx
        exact ⟨_, _, _, e, by omega⟩

/-! ## the invariant -/
structure LInv (E : Env) (s : Led) : Prop where
  leaves : s.leaves.Nodup
  shape : ∀ l ∈ s.leaves, Shape s.filed s.ctx.length l
  filed : s.filed.Nodup
  opens : ∀ x ∈ s.filed, ∃ g, ∃ o : Opening, x = o.nf g ∧ (o.val = 0 ∨ o.lam g ∈ s.leaves)
  roots : ∀ c ∈ s.ctx, ∀ k x, noteAt E.depth k c.1 = some x → x ∈ s.leaves ∨ x = emptyT
  log : s.filed = s.acc.flatMap (·.2.2.nfs)
  acc : ∀ r ∈ s.acc, TxFacts E (r.2.2.P E r.2.1) r.2.2.acts ∧ r.2.2.h + 11 ≤ r.1 ∧ r.1 ≤ r.2.2.h + 64
  pool : s.pool + sumV (s.filed.map lamOf) = sumV s.leaves
  supply : s.pool + s.ext + s.burnt + s.bburn + s.fees = s.issued

theorem LInv.lams {E s} (I : LInv E s) : (s.filed.map lamOf).Nodup :=
  nodup_map_on I.filed fun x hx y hy e => by
    obtain ⟨_, o, rfl, _⟩ := I.opens x hx
    obtain ⟨_, o', rfl, _⟩ := I.opens y hy
    exact (nf_unique e).1

theorem c_mem {s : Led} {h} (hh : h < s.ctx.length) : s.c h ∈ s.ctx := by
  simp [Led.c, List.getD, hh]
theorem core_facts {E s tx} (h : CoreOK {} E s (.tx tx)) : TxFacts E (tx.P E (s.c tx.h)) tx.acts :=
  cells_facts h.1 h.2.2.2.2
theorem act_src {E s tx} (I : LInv E s) (h : CoreOK {} E s (.tx tx)) {x} (hx : x ∈ tx.acts) :
    x.nf = x.o.nf x.alg ∧ (x.o.val = 0 ∨ x.o.lam x.alg ∈ s.leaves) := by
  have L := (core_facts h).loc x hx
  refine ⟨L.nf, L.src.imp id fun hs => ?_⟩
  have hh : tx.h < s.ctx.length := by have := h.2.2.2.1; omega
  exact (I.roots _ (c_mem hh) _ _ hs).resolve_right (lam_ne_empty _ _)

theorem linv_init (E) : LInv E {} := by
  constructor <;> simp

theorem linv_step {E s e} (I : LInv E s) (h : StepOK {} E s e) : LInv E (apply {} E s e) := by
  obtain ⟨hc, hf⟩ := h
  have hf := hf rfl
  cases e with
  | tx tx =>
    have F := core_facts hc
    obtain ⟨o1, o2, o3⟩ := out_facts F
    have t3 := (tail_facts _ F.loc).2.2
    have bal := F.bal
    change (outLeaves (tx.phi E (s.c tx.h).2) tx.cms).map rhoOf = tx.nfs at o1
    change sumV (outLeaves (tx.phi E (s.c tx.h).2) tx.cms) + tx.phi E (s.c tx.h).2 = _ at o2
    change ∀ l ∈ outLeaves (tx.phi E (s.c tx.h).2) tx.cms, _ at o3
    change sumV (tx.nfs.map lamOf) = _ at t3
    change _ = tx.pub at bal
    have rin : ∀ l ∈ outLeaves (tx.phi E (s.c tx.h).2) tx.cms, rhoOf l ∈ tx.nfs :=
      fun l hl => o1 ▸ List.mem_map_of_mem hl
    constructor <;> simp only [apply]
    · refine List.nodup_append.2 ⟨I.leaves, nodup_of_map rhoOf (o1 ▸ hf.1), fun x hx y hy e => ?_⟩
      subst e
      rcases I.shape x hx with ⟨_, _, _, hr⟩ | ⟨c, mu, h, j, e, _⟩
      · exact (hf.2 _ (rin x hy)).2 hr
      · obtain ⟨c', amt, e'⟩ := o3 x hy
        rw [e] at e'; simp [leafT] at e'
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact (I.shape l hl).imp (fun ⟨c, amt, e, hr⟩ => ⟨c, amt, e, List.mem_append_left _ hr⟩) id
      · obtain ⟨c, amt, e⟩ := o3 l hl
        exact .inl ⟨c, amt, e, List.mem_append_right _ (rin l hl)⟩
    · exact List.nodup_append.2 ⟨I.filed, hf.1, fun x hx y hy e => (hf.2 y hy).2 (e ▸ hx)⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨g, o, e, ho⟩ := I.opens x hx
        exact ⟨g, o, e, ho.imp id (List.mem_append_left _)⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := act_src I hc hy
        exact ⟨_, y.o, this.1, this.2.imp id (List.mem_append_left _)⟩
    · exact fun c hcm k x hx => (I.roots c hcm k x hx).imp (List.mem_append_left _) id
    · simp [I.log]
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact I.acc r hr
      · rw [List.mem_singleton] at hr; subst hr
        exact ⟨F, hc.2.2.2.1, hc.2.2.1 rfl⟩
    · have := I.pool
      simp only [List.map_append, sumV_append]; omega
    · have := I.supply; omega
  | transparent xin xout =>
    exact { I with supply := by have := I.supply; simp only [apply]; omega }
  | close mints xout lay b cl =>
    obtain ⟨m1, m2, m3⟩ := mint_facts s.ctx.length mints 0
    obtain ⟨_, _, _, _, cb, _, ls, _⟩ := hc
    have cb := cb rfl
    constructor <;> simp only [apply]
    · refine List.nodup_append.2 ⟨I.leaves, m1, fun x hx y hy e => ?_⟩
      subst e
      obtain ⟨c', mu', k, e', _⟩ := m3 x hy
      rcases I.shape x hx with ⟨_, _, e, _⟩ | ⟨c, mu, h, j, e, _⟩ <;>
        (rw [e] at e'; simp [leafT] at e')
      omega
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact (I.shape l hl).imp id fun ⟨c, mu, h, j, e, hr⟩ => ⟨c, mu, h, j, e, by simp; omega⟩
      · obtain ⟨c, mu, k, e, _⟩ := m3 l hl
        exact .inr ⟨c, mu, _, k, e, by simp⟩
    · exact I.filed
    · intro x hx
      obtain ⟨g, o, e, ho⟩ := I.opens x hx
      exact ⟨g, o, e, ho.imp id (List.mem_append_left _)⟩
    · intro c hcm k x hx
      rcases List.mem_append.1 hcm with hcm | hcm
      · exact (I.roots c hcm k x hx).imp (List.mem_append_left _) id
      · rw [List.mem_singleton] at hcm; subst hcm
        exact (lay_sound hx).elim (ls x) .inr
    · exact I.log
    · exact I.acc
    · have := I.pool
      simp only [sumV_append]; omega
    · have := I.supply; omega

theorem linv_steps {E s s'} (I : LInv E s) (h : Steps {} E s s') : LInv E s' := by
  induction h with
  | refl => exact I
  | step e _ hs ih => exact linv_step ih hs
theorem linv {E s} (h : Reach {} E s) : LInv E s := linv_steps (linv_init E) h

/-! ## theorems -/
/-- leaves at different positions (mints included) have different nullifiers, under any openings -/
theorem leaf_nf_distinct {E s} (h : Reach {} E s) {i j : Nat} {g g'} {o o' : Opening}
    (hi : s.leaves[i]? = some (o.lam g)) (hj : s.leaves[j]? = some (o'.lam g')) (ne : i ≠ j) :
    o.nf g ≠ o'.nf g' := fun e => by
  rw [← nf_inj e] at hj
  obtain ⟨li, _⟩ := List.getElem?_eq_some_iff.1 hi
  exact ne ((List.Nodup.getElem?_inj li (linv h).leaves).1 (hi.trans hj.symm))

theorem mem_unspent {s : Led} {l} : l ∈ s.unspent ↔ l ∈ s.leaves ∧ l ∉ s.filed.map lamOf := by
  simp only [Led.unspent, List.mem_filter, decide_eq_true_eq]
/-- for an openable leaf, unspent means exactly: its nf is not filed -/
theorem unspent_iff {E s} (h : Reach {} E s) {g} {o : Opening} :
    o.lam g ∈ s.unspent ↔ o.lam g ∈ s.leaves ∧ o.nf g ∉ s.filed := by
  rw [mem_unspent]
  refine and_congr_right fun _ => not_congr ⟨fun hm => ?_, fun hm => List.mem_map.2 ⟨_, hm, rfl⟩⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
  obtain ⟨_, o', rfl, _⟩ := (linv h).opens x hx
  exact (nf_unique e).1 ▸ hx

theorem solvency {E s} (h : Reach {} E s) : s.pool = ((s.unspent.map valOf).sum : Nat) ∧ 0 ≤ s.pool := by
  have I := linv h
  have := sumV_split _ _ I.leaves I.lams fun l hl => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨_, o, rfl, ho⟩ := I.opens x hx
    exact ho
  have p := I.pool
  change sumV s.leaves = sumV s.unspent + _ at this
  change s.pool = (sumV s.unspent : Nat) ∧ _
  omega
theorem supply {E s} (h : Reach {} E s) : s.pool + s.ext + s.burnt + s.bburn + s.fees = s.issued := (linv h).supply
/-- no inflation: unspent shielded value plus ext, burns and open fees equal the issuance -/
theorem no_inflation {E s} (h : Reach {} E s) :
    ((s.unspent.map valOf).sum : Nat) + s.ext + s.burnt + s.bburn + s.fees = s.issued := by
  rw [← (solvency h).1]; exact supply h
theorem issued_eq {E s} (h : Reach {} E s) :
    s.issued = (((List.range s.ctx.length).map E.subsidy).sum : Nat) := by
  induction h with
  | refl => rfl
  | step e _ _ ih =>
    cases e with
    | tx => exact ih
    | transparent => exact ih
    | close => simp only [apply, ih, List.length_append, List.length_singleton, List.range_succ]; simp

/-- the burn rule and the fee split never go negative -/
theorem burn_nonneg {E s} (h : Reach {} E s) :
    (∀ c ∈ s.ctx, E.bmin ≤ c.2) ∧ 0 ≤ s.burnt ∧ 0 ≤ s.bburn ∧ 0 ≤ s.fees := by
  induction h with
  | refl => simp
  | @step s e _ hs ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    cases e with
    | tx tx =>
      have hb := i1 _ (c_mem (h := tx.h) (by have := hs.1.2.2.2.1; omega))
      have a1 := Nat.mul_le_mul_left tx.cells.length hb
      refine ⟨i1, ?_, ?_, ?_⟩ <;> simp only [apply, Tx.phi, Tx.share] <;> omega
    | transparent xin xout =>
      have : xout ≤ xin := hs.1
      refine ⟨i1, i2, i3, ?_⟩; simp only [apply]; omega
    | close mints xout lay b cl =>
      obtain ⟨_, _, b1, ⟨_, b2⟩, _⟩ := hs.1
      have := b2 rfl
      refine ⟨fun c hc => ?_, by simp only [apply]; omega, by simp [apply], by simp [apply]⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact i1 c hc
      · rw [List.mem_singleton] at hc; subst hc; exact b1
theorem sh_txid {E} {x y : Tx} (h : x.sh E = y.sh E) : x.txid E = y.txid E ∧ x.xin = y.xin := by
  simp only [Tx.sh, Tm.H.injEq, Tm.p.injEq, Tm.n.injEq, true_and] at h
  exact ⟨by rw [Tx.txid, h.1]; rfl, h.2⟩
theorem txid_eff {E} {x y : Tx} (h : x.txid E = y.txid E) :
    x.nfs = y.nfs ∧ x.cms = y.cms ∧ x.rest = y.rest ∧ x.xd = y.xd ∧ x.xout = y.xout ∧ x.nX = y.nX := by
  simp only [Tx.txid, Tx.eff, Tm.H.injEq, Tm.p.injEq, Tm.n.injEq, true_and] at h
  exact ⟨enc_inj h.1, enc_inj h.2.1, h.2.2⟩
theorem txid_once {E s} (h : Reach {} E s) :
    (s.acc.map (·.2.2.txid E)).Nodup ∧ (s.acc.map (·.2.2.sh E)).Nodup := by
  have I := linv h
  have ne : ∀ r ∈ s.acc, r.2.2.nfs ≠ [] := fun r hr => by
    simpa [Tx.nfs] using (I.acc r hr).1.ne
  exact ⟨nodup_of_flatMap (fun _ _ e => (txid_eff e).1) _ (I.log ▸ I.filed) ne,
    nodup_of_flatMap (fun _ _ e => (txid_eff (sh_txid e).1).1) _ (I.log ▸ I.filed) ne⟩

theorem mono_step {R E s e} : s.leaves <+: (apply R E s e).leaves ∧ s.filed <+: (apply R E s e).filed ∧
    s.ctx <+: (apply R E s e).ctx ∧ s.acc <+: (apply R E s e).acc := by
  cases e <;> simp [apply]
theorem mono {R E s s'} (h : Steps R E s s') :
    s.leaves <+: s'.leaves ∧ s.filed <+: s'.filed ∧ s.ctx <+: s'.ctx ∧ s.acc <+: s'.acc := by
  induction h with
  | refl => simp
  | step e _ _ ih =>
    exact ⟨ih.1.trans mono_step.1, ih.2.1.trans mono_step.2.1, ih.2.2.1.trans mono_step.2.2.1,
      ih.2.2.2.trans mono_step.2.2.2⟩
theorem c_prefix {s s' : Led} (p : s.ctx <+: s'.ctx) {h} (hh : h < s.ctx.length) : s'.c h = s.c h := by
  obtain ⟨r, e⟩ := p
  simp [Led.c, ← e, List.getD, List.getElem?_append_left hh]
theorem steps_trans {R E s s' s''} (h : Steps R E s s') (h' : Steps R E s' s'') : Steps R E s s'' := by
  induction h' with
  | refl => exact h
  | step e _ hs ih => exact .step e ih hs

/-- a leaf present after a close is under the root of the block that this close closes; roots_complete extends this to every later block, for ever -/
theorem close_complete {R E s mints xout lay b cl} (hs : StepOK R E s (.close mints xout lay b cl)) {x}
    (hx : x ∈ (apply R E s (.close mints xout lay b cl)).leaves) :
    ∃ k, noteAt E.depth k ((apply R E s (.close mints xout lay b cl)).c s.ctx.length).1 = some x := by
  obtain ⟨_, _, _, _, _, ll, _, lc⟩ := hs.1
  obtain ⟨k, hk⟩ := lay_complete ll (lc x hx)
  exact ⟨k, by simpa [apply, Led.c, List.getD] using hk⟩
theorem roots_complete {R E s s'} (h : Steps R E s s') {x} (hx : x ∈ s.leaves) {t}
    (lo : s.ctx.length ≤ t) (hi : t < s'.ctx.length) : ∃ k, noteAt E.depth k (s'.c t).1 = some x := by
  induction h with
  | refl => omega
  | @step s1 e h1 hs ih =>
    by_cases c : t < s1.ctx.length
    · rw [c_prefix mono_step.2.2.1 c]; exact ih c
    · cases e with
      | tx => exact absurd hi c
      | transparent => exact absurd hi c
      | close mints xout lay b cl =>
        have : t = s1.ctx.length := by simp [apply] at hi; omega
        subst this
        exact close_complete hs (((mono h1).1.trans mono_step.1).subset hx)
/-- nf is the only shielded conflict while the anchor lives -/
theorem stays_valid {R E s s' tx} (hs : StepOK R E s (.tx tx)) (h : Steps R E s s') (hR : R.newNf = true)
    (age : s'.ctx.length ≤ tx.h + 64) (free : ∀ x ∈ tx.nfs, x ∉ s'.filed) : StepOK R E s' (.tx tx) := by
  obtain ⟨⟨c1, c2, _, c4, c5⟩, hf⟩ := hs
  have p := (mono h).2.2.1
  have := p.length_le
  refine ⟨⟨c1, c2, fun _ => age, by omega, ?_⟩, fun _ => ⟨(hf hR).1, fun x hx => ⟨((hf hR).2 x hx).1, free x hx⟩⟩⟩
  rw [c_prefix p (by omega)]; exact c5

/-- the logged context of an accepted transaction is ctx(h) -/
theorem acc_ctx {R E s} (h : Reach R E s) : ∀ r ∈ s.acc, r.2.2.h < s.ctx.length ∧ r.2.1 = s.c r.2.2.h := by
  induction h with
  | refl => simp
  | @step s1 e _ hs ih =>
    intro r hr
    have p := (mono_step (R := R) (E := E) (s := s1) (e := e)).2.2.1
    have key : r.2.2.h < s1.ctx.length ∧ r.2.1 = s1.c r.2.2.h := by
      cases e with
      | tx tx =>
        rcases List.mem_append.1 hr with hr | hr
        · exact ih r hr
        · rw [List.mem_singleton] at hr; subst hr
          exact ⟨by have := hs.1.2.2.2.1; show tx.h < _; omega, rfl⟩
      | transparent => exact ih r hr
      | close => exact ih r hr
    exact ⟨Nat.lt_of_lt_of_le key.1 p.length_le, by rw [c_prefix p key.1]; exact key.2⟩
end ShieldedLedgerModel
