import SeedRecovery.FoundTheorem
/-! One record, and the fee note, spends, history and parents. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List
variable {W β γ : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {B : Bs W β γ} {D : List (Call W)} {bc : BC W β γ}
  {nfC : W → U → List (Call W)} {Sg : W × W → Prop} {ch : List (List (Body W))} {ins : Nat → Nat → List (Note W)} {rt : Nat → W}
  {au vr au' vr' : W} {q : SReq W} {ev : Evd W β γ} {ls : List (Line W)} {t i j : Nat} {b : Body W} {a : Line W} {x y : Cr W} {ρ : Rw W} {s : List (ChainCircuits.SeedWallet.Ev W)}
theorem At.uniq {b'} (h : At ch t i b) (h' : At ch t i b') : b = b' := by
  obtain ⟨_, a, e⟩ := h; obtain ⟨_, a', e'⟩ := h'; cases a.symm.trans a'; exact Option.some.inj (e.symm.trans e')
theorem run_src {e} : ∀ {l s}, e ∈ X.run o P Hs au vr s l → e ∈ s ∨ ∃ ρ ∈ l, ∃ u, u ++ X.evs o P Hs au vr u ρ ⊆ X.run o P Hs au vr s l ∧ e ∈ X.evs o P Hs au vr u ρ
  | [], _, h => .inl h
  | ρ :: l, s, h => (run_src (l := l) h).elim (fun h => (mem_append.1 h).imp_right fun h => ⟨ρ, .head _, s, (run_pre (l := l)).subset, h⟩)
      fun ⟨ρ, m, u⟩ => .inr ⟨ρ, .tail _ m, u⟩
theorem parent_sp {z} (h : z ∈ parents (X.Rec o P Hs au vr ch)) : ∃ n, .sp z.t z.i n ∈ X.Rec o P Hs au vr ch := by
  obtain ⟨mk, h⟩ : ∃ mk, .hist z.t z.i mk true ∈ X.Rec o P Hs au vr ch := by
    have := (mem_filter.1 h).2; simp only [Bool.or_eq_true, contains_iff_mem] at this; exact this.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨ρ, _, u, su, e⟩ := (run_src h).resolve_left nofun
  obtain ⟨ok, e1, e2, e3⟩ : X.oOk o vr ρ = true ∧ z.t = ρ.t ∧ z.i = ρ.i ∧ spends (u ++ X.own1 o P Hs au vr u ρ) ρ.t ρ.i = true := by
    simp only [Ver.evs, Ver.own, mem_append, mem_map, mem_ite_nil_right, mem_flatMap, mem_cons, not_mem_nil, ChainCircuits.SeedWallet.Ev.hist.injEq] at e
    obtain ⟨_, _, ⟨⟩⟩ | ⟨ok, e | ⟨_, _, ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | e | ⟨⟨⟩⟩⟩⟩ := e
    · simp [own1] at e
    · exact ⟨ok, e.1, e.2.1, e.2.2.2.symm⟩
  obtain ⟨y, my, ey⟩ := any_eq_true.1 e3
  cases y <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, ← e1, ← e2] at ey
  obtain ⟨rfl, rfl⟩ := ey
  exact ⟨_, su ((mem_append.1 my).elim (mem_append_left _) fun y => by simp [Ver.evs, ok, Ver.own, y])⟩
theorem dups_nodup {α} [DecidableEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with | _ n ih =>
  cases l with
  | nil => simp
  | cons a l => rw [eraseDups_cons]; exact nodup_cons.2 ⟨by simp [mem_eraseDups], ih _ (by have := length_filter_le (fun b => !b == a) l; simp at h; omega) _ rfl⟩
theorem zip_pw {α} (l : List α) (n) : (l.zipIdx n).Pairwise fun a b => a.2 ≠ b.2 := pairwise_map.1 (zipIdx_map_snd n l ▸ nodup_range')
theorem rowsB_pl {ρ} (h : ρ ∈ X.rowsB o t i b) : ρ.t = t ∧ ρ.i = i := by
  obtain ⟨_, _, rfl⟩ := mem_map.1 (mem_ite_nil_right.1 h).2; exact ⟨rfl, rfl⟩
theorem rows_nodup : (X.rows o ch).Nodup := by
  refine pairwise_flatMap.2 ⟨fun B _ => pairwise_flatMap.2 ⟨fun y _ => ?_, (zip_pw ..).imp fun n u a v b e => n ?_⟩, (zip_pw ..).imp fun n u a v b e => n ?_⟩
  · unfold rowsB; split; exact pairwise_map.2 (nodup_range.imp fun n e => n (congrArg Rw.r e)); exact .nil
  · rw [← (rowsB_pl a).2, e, (rowsB_pl b).2]
  · obtain ⟨_, _, a⟩ := mem_flatMap.1 a; obtain ⟨_, _, b⟩ := mem_flatMap.1 b; rw [← (rowsB_pl a).1, e, (rowsB_pl b).1]
variable (o P X au vr) in
/-- a credit names an address of the account in full -/
structure Mine (x : Cr W) : Prop where
  pk : x.nt.pk = pkJ o P au vr x.j
  pay : ∀ k, x.ch = some k → X.shw o P au vr x.j = some x.fp ∧ x.nt = X.note o x.nt.pk x.fp k x.nt.psi x.nt.v (X.ht o x.text) ∧ X.v0 ≤ x.nt.v
  fee : x.ch = none → 2 ^ 56 ≤ x.j ∧ x.j < 2 ^ 256 ∧ x.fp = zero o ∧ x.text = []
variable (o) in
def From (ρ : Rw W) (x : Cr W) : Prop := x.t = ρ.t ∧ if x.ch.isSome then (x.nt.cm o, x.nt.psi) ∈ ρ.prs else ρ.r + 1 = ρ.c ∧ x.nt.cm o = ρ.cmF
theorem From.leaf {r} (h : From o (X.row o t i b r) x) : (if x.ch.isSome then x.nt.cm o ∈ fsts b else x.nt.cm o = b.cmF) ∧ x.nt.cm o ∈ b.leaves := by
  have h := h.2; split at h <;> simp only [*, ite_true, ite_false, Bool.false_eq_true]
  · have := mem_map_of_mem (f := Prod.fst) (mem_of_mem_drop (mem_of_mem_take h)); exact ⟨this, mem_append_left _ this⟩
  · exact ⟨rfl, mem_append_right _ (.head _)⟩
variable (o P X au vr) in
/-- the calls that open a credit -/
def crC (x : Cr W) : List (Call W) := (DomainTagNumber.key, [vr, o.num (2 : Nat), o.num x.j]) :: (ttx, X.par :: x.text) :: (openC o (pakV o au vr x.j) x.nt ++ mkC o (pakV o au vr x.j) x.nt ++
  x.ch.toList.flatMap fun k => lnkC o X x.nt.pk x.fp k x.nt.psi x.nt.v (X.ht o x.text))
theorem crC_note (h : crC o X au vr x ⊆ D) : noteC o x.nt ⊆ D := by
  simp only [crC, openC, noteC, cons_subset, append_subset] at h ⊢; exact ⟨h.2.2.1.1.1, h.2.2.1.1.2.1, nil_subset _⟩
theorem crC_open (h : crC o X au vr x ⊆ D) : openC o (pakV o au vr x.j) x.nt ⊆ D ∧ mkC o (pakV o au vr x.j) x.nt ⊆ D := by
  simp only [crC, cons_subset, append_subset] at h; exact h.2.2.1
variable (c : Cx o P D) (L : Law o P X) (F : Facts o P Hs D Sg nfC ch ins)
include L
theorem fat_sound (h : x ∈ X.fat o P au vr ρ) : Mine o P X au vr x ∧ From o ρ x ∧ x.ch.isSome = true ∧ ρ.e.d.isSome = true := by
  unfold Ver.fat at h; split at h; swap; cases h
  simp only [L.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, mem_ite_nil_right, mem_map, mem_filterMap, dOk] at h
  obtain ⟨⟨⟨⟨⟨d, _⟩, _⟩, e1⟩, e2⟩, n, ⟨g, mg, eg⟩, rfl⟩ := h
  obtain ⟨u, v, w⟩ := opn_some L eg; have p := congrArg Note.pk u
  refine ⟨⟨p.trans e2, ?_, nofun⟩, ⟨rfl, (v ▸ mg :)⟩, rfl, by rw [d]; rfl⟩
  rintro _ ⟨⟩; exact ⟨by rw [shw, ite_eq_left (Nat.mod_lt _ (by decide)), e1, e2]; rfl, by rw [p]; exact u, w⟩
theorem thin_sound (h : x ∈ X.thin o s ρ) : ((∀ y ∈ crs s, Mine o P X au vr y) → Mine o P X au vr x) ∧ From o ρ x ∧ x.ch.isSome = true ∧ ρ.e.d.isSome = false := by
  simp only [thin, listed, mem_eraseDups, mem_flatMap, mem_filter, mem_map, mem_filterMap, Option.ite_none_right_eq_some, Option.map_eq_some_iff, nOk,
    Bool.and_eq_true] at h
  obtain ⟨_, ⟨⟨y, my, _, k, ek, rfl⟩, d, _⟩, n, ⟨g, mg, eg⟩, rfl⟩ := h
  obtain ⟨u, v, w⟩ := opn_some L eg; have p := congrArg Note.pk u
  refine ⟨fun f => ⟨p.trans (f y my).pk, ?_, nofun⟩, ⟨rfl, (v ▸ mg :)⟩, rfl, by simpa using d⟩
  rintro _ ⟨⟩; exact ⟨((f y my).pay k ek).1, by rw [p]; exact u, w⟩
theorem fee_sound : (X.feeCr o P au vr ρ).Nodup ∧ ∀ x ∈ X.feeCr o P au vr ρ, Mine o P X au vr x ∧ From o ρ x ∧ x.ch = none := by
  unfold feeCr; split; swap; simp
  dsimp only; split; swap; simp
  next h =>
  simp only [L.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨by simp, forall_mem_singleton.2 ⟨⟨rfl, nofun, fun _ => ⟨by simp [jF], by simp only [jF]; omega, rfl, rfl⟩⟩, ⟨rfl, h⟩, rfl⟩⟩
theorem evs_sound (h : x ∈ crs (X.evs o P Hs au vr s ρ)) : ((∀ y ∈ crs s, Mine o P X au vr y) → Mine o P X au vr x) ∧ From o ρ x := by
  simp only [crs_evs, mem_append, mem_ite_nil_right] at h
  obtain (h | h) | h := h
  · exact ⟨fun _ => (fat_sound L h).1, (fat_sound L h).2.1⟩
  · exact ⟨(thin_sound L h).1, (thin_sound (au := au) (vr := vr) L h).2.1⟩
  · exact ⟨fun _ => ((fee_sound L).2 x h.2).1, ((fee_sound L).2 x h.2).2.1⟩
theorem evs_nodup (n : ρ.prs.Nodup) : (crs (X.evs o P Hs au vr s ρ)).Nodup := by
  rw [crs_evs]
  refine nodup_append.2 ⟨nodup_append.2 ⟨?_, ?_, fun x a y b _ => ?_⟩, by split; exact (fee_sound L).1; exact .nil, fun x a y b e => ?_⟩
  · unfold Ver.fat; split; swap; exact .nil
    dsimp only; split; swap; exact .nil
    exact (n.filterMap fun g g' u a b => (opn_some L a).2.1.symm.trans (opn_some L b).2.1).map fun u v e => Prod.ext (congrArg Cr.nt e) (congrArg Cr.text e)
  · exact dups_nodup _
  · simpa [(fat_sound L a).2.2.2] using (thin_sound (au := au) (vr := vr) L b).2.2.2
  · have := ((fee_sound L).2 y (mem_ite_nil_right.1 b).2).2.2
    simpa [e, this] using (mem_append.1 a).elim (fat_sound L · |>.2.2.1) (thin_sound (au := au) (vr := vr) L · |>.2.2.1)
/-- for any payers and any chain, a credit is a note on an address of the account, filed by a cell of the chain at that height -/
theorem Rec_sound (h : .cr x ∈ X.Rec o P Hs au vr ch) : Mine o P X au vr x ∧ ∃ i b r, At ch x.t i b ∧ From o (X.row o x.t i b r) x := by
  refine ⟨run_ind (Q := fun _ s => ∀ y ∈ crs s, Mine o P X au vr y) nofun (fun _ _ s _ f y m => ?_) x (mem_crs.2 h), ?_⟩
  · rw [crs, filterMap_append] at m; exact (mem_append.1 m).elim (f y) fun m => (evs_sound L m).1 f
  · obtain ⟨_, m, _, _, e⟩ := (run_src h).resolve_left nofun
    obtain ⟨t, i, b, r, a, _, _, rfl⟩ := mem_rows.1 m; have := (evs_sound L (mem_crs.2 e)).2
    cases (this.1 : x.t = t); exact ⟨i, b, r, a, this⟩
/-- a credit below t is in the record of the first t blocks -/
theorem Rec_low (h : .cr x ∈ X.Rec o P Hs au vr ch) (l : x.t < t) : .cr x ∈ X.Rec o P Hs au vr (ch.take t) := by
  rcases Nat.le_total ch.length t with g | g; · rwa [take_of_length_le g]
  rw [← take_append_drop t ch, Rec, rows, zipIdx_append, flatMap_append, run_app] at h
  refine (run_src h).resolve_right fun ⟨ρ, m, _, _, e⟩ => ?_
  obtain ⟨B, mB, m⟩ := mem_flatMap.1 m; obtain ⟨_, _, m⟩ := mem_flatMap.1 m
  have := le_snd_of_mem_zipIdx mB; have := (rowsB_pl m).1; have := (evs_sound L (mem_crs.2 e)).2.1
  simp only [length_take] at *; omega
include c
/-- cm fixes note, address, link and text, whoever reads -/
theorem one_reading {k k'} (a : Mine o P X au vr x) (b : Mine o P X au' vr' y) (u : crC o X au vr x ⊆ D) (v : crC o X au' vr' y ⊆ D) (e : x.nt.cm o = y.nt.cm o) :
    x.nt = y.nt ∧ vr = vr' ∧ x.j = y.j ∧ (x.ch = some k → y.ch = some k' → x.fp = y.fp ∧ k = k' ∧ x.text = y.text) := by
  have n := c.note (crC_note u) (crC_note v) e
  have lt : ∀ {au vr x}, Mine o P X au vr x → x.j < 2 ^ 256 := fun {_ _ x} a => by
    cases e : x.ch with
    | none => exact (a.fee e).2.1
    | some k => have := (Option.ite_none_right_eq_some.1 (a.pay k e).1).1; omega
  have p := a.pk.symm.trans (n ▸ b.pk)
  simp only [pkJ, PK.pk, u_on c.ok.on] at p
  simp only [crC, openC, cons_subset, append_subset] at u v
  have g := (c.nc.args u.1 v.1 (cons.inj (c.nc.args u.2.2.1.1.2.2.2.1 v.2.2.1.1.2.2.2.1 (c.two u.2.2.1.1.2.2.1 v.2.2.1.1.2.2.1 p).2).2).1).2
  simp only [cons.injEq, true_and, and_true] at g
  refine ⟨n, g.1, c.num _ _ (lt a) (lt b) g.2, fun p q => ?_⟩
  simp only [p, q, Option.toList_some, flatMap_singleton] at u v
  obtain ⟨f1, f2, f3⟩ := lnk_inj c L u.2.2.2 v.2.2.2 ((a.pay k p).2.1.symm.trans (n.trans (b.pay k' q).2.1))
  exact ⟨f1, f2, (cons.inj (c.nc.args u.2.1 v.2.1 f3).2).2⟩
include F
/-- credits are distinct notes -/
theorem Rec_distinct (k : ∀ x, .cr x ∈ X.Rec o P Hs au vr ch → crC o X au vr x ⊆ D) : ((crs (X.Rec o P Hs au vr ch)).map (·.nt.cm o)).Nodup := by
  have nd : ∀ {t i b}, At ch t i b → b.pairs.Nodup ∧ b.cmF ∉ fsts b := fun a =>
    let ⟨u, _, v⟩ := nodup_append.1 (F.len a).2; ⟨.of_map _ u, fun m => v _ m _ (.head _) rfl⟩
  refine Nodup.map_on (fun x a y b e => ?_) ?_
  · replace a := mem_crs.1 a; replace b := mem_crs.1 b
    obtain ⟨a1, _, _, _, a2, a3⟩ := Rec_sound L a; obtain ⟨b1, _, _, _, b2, b3⟩ := Rec_sound L b
    obtain ⟨et, rfl⟩ := F.once a2 b2 (crC_note (k x a)) a3.leaf.2 (e ▸ b3.leaf.2)
    cases a2.uniq (et ▸ b2)
    have r := fun k1 k2 => one_reading (k := k1) (k' := k2) c L a1 b1 (k x a) (k y b) e
    have u := a3.leaf.1; have v := b3.leaf.1; have f := a1.fee; have g := b1.fee
    obtain ⟨_, _, _, _, _ | k1, _⟩ := x <;> obtain ⟨_, _, _, _, _ | k2, _⟩ := y <;> simp only [Option.isSome_none, Option.isSome_some, ite_true, ite_false, Bool.false_eq_true] at *
    · have := r au au; simp_all
    · exact ((nd a2).2 (u ▸ e ▸ v)).elim
    · exact ((nd a2).2 (v ▸ e ▸ u)).elim
    · have := r k1 k2; simp_all
  refine (run_ind (Q := fun a s => s = X.run o P Hs au vr [] a ∧ (crs s).Nodup) ⟨rfl, .nil⟩ fun a ρ s p ⟨e, n⟩ => ⟨e ▸ run_snoc.symm, ?_⟩).2
  obtain ⟨t, i, b, r, a1, _, _, rfl⟩ := mem_rows.1 (p.subset (mem_append_right _ (.head _)))
  rw [crs, filterMap_append]
  refine nodup_append.2 ⟨n, evs_nodup (ρ := X.row o t i b r) L ((nd a1).1.sublist ((take_sublist ..).trans (drop_sublist ..))), fun x u _ v e' => ?_⟩
  subst e' e
  obtain ⟨ρ, m, _, _, w⟩ := (run_src (mem_crs.1 u)).resolve_left nofun
  obtain ⟨t', i', b', r', a2, _, _, rfl⟩ := mem_rows.1 (p.subset (mem_append_left _ m))
  have f1 := (evs_sound L v).2; have f2 := (evs_sound L (mem_crs.2 w)).2
  obtain ⟨rfl, rfl⟩ := F.once a1 a2 (crC_note (k x ((run_mono ((prefix_append ..).trans p)).subset (mem_crs.1 u)))) f1.leaf.2 f2.leaf.2
  cases a1.uniq a2
  refine (nodup_append.1 (rows_nodup.sublist p.sublist)).2.2 _ m _ (.head _) (congrArg _ ?_)
  replace f1 := f1.2; replace f2 := f2.2
  split at f1 <;> simp only [*, ite_true, ite_false, Bool.false_eq_true, row] at f1 f2
  swap; · omega
  obtain ⟨k1, l1, e1⟩ := getElem_of_mem f1; obtain ⟨k2, l2, e2⟩ := getElem_of_mem f2
  simp only [getElem_take, getElem_drop, length_take] at l1 l2 e1 e2
  have := (nd a1).1.getElem_inj_iff.1 (e1.trans e2.symm)
  rcases Nat.lt_trichotomy r r' with g | g | g
  · have := Nat.mul_le_mul_right X.C g; rw [Nat.succ_mul] at this; omega
  · exact g.symm
  · have := Nat.mul_le_mul_right X.C g; rw [Nat.succ_mul] at this; omega
omit c in
/-- a spend in the record is a spend on the chain -/
theorem spent_true {n} (h : .sp t i n ∈ X.Rec o P Hs au vr ch) : ∃ b x, At ch t i b ∧ .cr x ∈ X.Rec o P Hs au vr ch ∧ x.nt = n ∧
    Hs.Nf (val o) ((pakV o au vr x.j).mkk o P n) b.x ∈ fsts b ∧ (crC o X au vr x ⊆ D → nfC ((pakV o au vr x.j).mkk o P n) b.x ⊆ D → n ∈ ins t i) := by
  obtain ⟨_, m, u, su, e⟩ := (run_src h).resolve_left nofun
  obtain ⟨_, _, b, r, a, _, _, rfl⟩ := mem_rows.1 m; obtain ⟨_, x, mx, rfl, rfl, rfl⟩ := sp_evs.1 e
  obtain ⟨m1, m2⟩ := mem_filter.1 mx; have m1 := su (mem_append_left _ (mem_crs.1 m1))
  have m2 : _ ∈ fsts b := (((take_sublist ..).trans (drop_sublist ..)).map _).subset (contains_iff_mem.1 (Bool.and_eq_true_iff.1 m2).2)
  obtain ⟨p, _, _, _, a', f⟩ := Rec_sound L m1
  exact ⟨b, x, a, m1, rfl, m2, fun k k' => F.burn a a' (crC_open k).1 p.pk f.leaf.2 k' m2⟩
section
variable (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b)
include m
theorem Mn.spent {S} (s : In o P Hs X au vr ch t i b S) (h : .cr x ∈ X.Rec o P Hs au vr ch) (k : crC o X au vr x ⊆ D) (n : x.nt ∈ ins t i) :
    ∃ r < b.As.length, x ∈ spent o P Hs au vr (S r) (X.row o t i b r) := by
  obtain ⟨p, _, _, _, a, f⟩ := Rec_sound L h
  obtain ⟨g, mg, e⟩ := mem_map.1 (F.shows m.at' n (crC_open k).1 p.pk).1
  rw [← take_length (l := b.pairs), (m.shp c L F).1.1, Nat.mul_comm, ← slices] at mg
  obtain ⟨r, l, mg⟩ := mem_flatMap.1 mg
  exact ⟨r, mem_range.1 l, mem_filter.2 ⟨mem_crs.2 (s.lo _ (Rec_low L h (F.born m.at' n a f.leaf.2))),
    Bool.and_eq_true_iff.2 ⟨decide_eq_true (F.born m.at' n a f.leaf.2), contains_iff_mem.2 (mem_map.2 ⟨g, mg, e⟩)⟩⟩⟩
/-- credited inputs are spent -/
theorem found_spent (h : .cr x ∈ X.Rec o P Hs au vr ch) (k : crC o X au vr x ⊆ D) (n : x.nt ∈ ins t i) : .sp t i x.nt ∈ X.Rec o P Hs au vr (ch.take (t + 1)) := by
  obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au) (vr := vr) m.at' (m.shp c L F)
  obtain ⟨r, l, g⟩ := m.spent c L F s h k n
  exact s.hi _ l (s.ev _ (sp_evs.2 ⟨m.oOk c L F l, x, g, rfl, rfl, rfl⟩))
theorem Mn.fee : ∃ n r, q.chg o P = some n ∧ r + 1 = b.As.length ∧
    X.feeCr o P au vr (X.row o t i b r) = [⟨atFee n b.fee.toNat, X.jF o (X.chg o vr) ev.z, zero o, [], none, t⟩] := by
  obtain ⟨n, e1, e2, e3⟩ := (m.chk c L F).fee; have hd := m.hd c L F; have ln := m.len c L F
  obtain ⟨f1, f2⟩ := F.fee m.at' m.pr.run hd e1
  obtain ⟨f, ef, en⟩ := Option.map_eq_some_iff.1 e1
  have ne : 0 < q.cells.length := length_pos_iff.2 fun z => by simp [SReq.fee, z] at ef
  have ps : b.As.getD (b.As.length - 1) (zero o) = n.psi := by rw [← en]; simp only [u_on c.ok.on, SReq.hi, (m.chk c L F).lo, ln, hd, Nat.zero_add]
  rw [hd] at e3
  refine ⟨n, b.As.length - 1, e1, by omega, ?_⟩
  simp only [feeCr, row, ps, e3, rcd, mask_mask L, get_put L f2, ← e2, f1, show b.As.length - 1 + 1 = b.As.length by omega, beq_self_eq_true, Bool.or_true, Bool.and_self, ite_true]
/-- the fee note is credited, at the fee of the form mined, and the coin id is logged -/
theorem found_fee : ∃ n, q.chg o P = some n ∧ .cr ⟨atFee n b.fee.toNat, X.jF o (X.chg o vr) ev.z, zero o, [], none, t⟩ ∈ X.Rec o P Hs au vr (ch.take (t + 1)) ∧
    .sec t i b.coin b.lane ∈ X.Rec o P Hs au vr (ch.take (t + 1)) := by
  obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au) (vr := vr) m.at' (m.shp c L F)
  obtain ⟨n, r, e1, e2, e3⟩ := m.fee c L F
  refine ⟨n, e1, ?_, ?_⟩ <;> refine s.hi _ (Nat.le_of_eq e2) (s.ev _ ?_) <;> simp [Ver.evs, m.oOk c L F (show r < _ by omega), Ver.own, e3] <;> simp [row]
end
variable (G : H1 o P Hs X B D bc nfC Sg au vr)
include G
/-- under H1 every spend is seen -/
theorem seen (h : .cr x ∈ X.Rec o P Hs au vr ch) (k : crC o X au vr x ⊆ D) (a : At ch t i b) (n : x.nt ∈ ins t i) : .sp t i x.nt ∈ X.Rec o P Hs au vr (ch.take (t + 1)) :=
  let ⟨u, v⟩ := F.shows a n (crC_open k).1 (Rec_sound L h).1.pk
  let ⟨_, _, _, m⟩ := pressed c L F G a rfl (crC_open k).2 v u; found_spent c L F m h k n
/-- nobody plants a parent: its bundle was pressed -/
theorem parent_pressed {z} (h : z ∈ parents (X.Rec o P Hs au vr ch)) (k : ∀ x, .cr x ∈ X.Rec o P Hs au vr ch → crC o X au vr x ⊆ D ∧ ∀ b, At ch z.t z.i b →
    nfC ((pakV o au vr x.j).mkk o P x.nt) b.x ⊆ D) : ∃ q ev ls b, Mn o P Hs X B D bc nfC ch au vr q ev ls z.t z.i b := by
  obtain ⟨_, y⟩ := parent_sp h
  obtain ⟨b, x, a, mx, rfl, f, _⟩ := spent_true L F y
  obtain ⟨q, ev, ls, m⟩ := pressed c L F G a rfl (crC_open (k x mx).1).2 ((k x mx).2 b a) f
  exact ⟨q, ev, ls, b, m⟩
variable (A : Base o B D bc ch rt) (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b)
include A m
/-- history lists a mined press, marked only for a section or for want of a credited input; with such an input its lines are parents -/
theorem found_hist : ∃ sp, .hist t i (b.coin != 0 || X.sec b.lane || !sp) sp ∈ X.Rec o P Hs au vr (ch.take (t + 1)) ∧
    (∀ a ∈ ls, .out ⟨a.nt, a.hr, a.ch, a.text, t, i⟩ ∈ X.Rec o P Hs au vr (ch.take (t + 1))) ∧
    ∀ x, .cr x ∈ X.Rec o P Hs au vr ch → crC o X au vr x ⊆ D → x.nt ∈ ins t i → sp = true ∧
      ∀ a ∈ ls, ⟨a.nt, a.hr, a.ch, a.text, t, i⟩ ∈ parents (X.Rec o P Hs au vr (ch.take (t + 1))) := by
  obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au) (vr := vr) m.at' (m.shp c L F)
  obtain ⟨n, r, e1, e2, e3⟩ := m.fee c L F
  have ow : ∀ k < b.As.length, X.own1 o P Hs au vr (S k) (X.row o t i b k) ⊆ S (k + 1) := fun k l _ y => s.ev _ (by simp [Ver.evs, m.oOk c L F l, Ver.own, y])
  have up : ∀ k < b.As.length, X.own1 o P Hs au vr (S k) (X.row o t i b k) ⊆ S r ++ X.own1 o P Hs au vr (S r) (X.row o t i b r) := fun k l _ y =>
    if e : k = r then mem_append_right _ (e ▸ y) else mem_append_left _ (s.mono (by omega) (ow k l y))
  have rd : (range b.As.length).all (fun k => (S r ++ X.own1 o P Hs au vr (S r) (X.row o t i b r)).contains (.own t i k true)) = true := all_eq_true.2 fun k l => by
    have l := mem_range.1 l; have ex := getElem?_eq_getElem (m.len c L F ▸ l)
    obtain ⟨_, y, _, z, u, v⟩ := (m.chk c L F).cell k _ ex
    refine contains_iff_mem.2 (up k l (mem_append_right _ (mem_singleton.2 (congrArg _ ?_))))
    obtain ⟨_, _, a, b⟩ | ⟨a, _, rfl, rfl, _⟩ := m.pay c L F ex z v
    · simp [a, ← b]
    · simp [ne_nil_of_mem (m.reads c L F G A (u (.head _)) s)]
  have h1 : ChainCircuits.SeedWallet.Ev.hist t i (b.coin != 0 || X.sec b.lane || !spends (S r ++ X.own1 o P Hs au vr (S r) (X.row o t i b r)) t i)
      (spends (S r ++ X.own1 o P Hs au vr (S r) (X.row o t i b r)) t i) ∈ X.Rec o P Hs au vr (ch.take (t + 1)) := by
    refine s.hi _ (Nat.le_of_eq e2) (s.ev _ (mem_append_right _ ?_))
    rw [m.oOk c L F (show r < _ by omega), ite_eq_left rfl, Ver.own, e3]
    refine mem_append_right _ (.tail _ (.tail _ (mem_singleton.2 ?_)))
    erw [rd]; simp [hasSec, row]
  have h2 : ∀ a ∈ ls, .out ⟨a.nt, a.hr, a.ch, a.text, t, i⟩ ∈ X.Rec o P Hs au vr (ch.take (t + 1)) := fun a h =>
    have l := (m.line c L F h).1; s.hi _ l (ow _ l (by simp [own1, m.reads c L F G A h s]))
  refine ⟨_, h1, h2, fun x h k n => ?_⟩
  obtain ⟨u, l, g⟩ := m.spent c L F s h k n
  have sp : spends (S r ++ X.own1 o P Hs au vr (S r) (X.row o t i b r)) t i = true :=
    any_eq_true.2 ⟨.sp t i x.nt, up u l (mem_append_left _ (mem_append_left _ (mem_map_of_mem g))), by simp⟩
  refine ⟨sp, fun a h => mem_filter.2 ⟨mem_outs.2 (h2 a h), ?_⟩⟩
  rw [sp] at h1; revert h1; cases (b.coin != 0 || X.sec b.lane || !true) <;> simp +contextual
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.Rec_distinct
#print axioms LedgerRules.Safe.SeedWalletLaws.found_fee
#print axioms LedgerRules.Safe.SeedWalletLaws.seen
#print axioms LedgerRules.Safe.SeedWalletLaws.spent_true
#print axioms LedgerRules.Safe.SeedWalletLaws.parent_pressed
#print axioms LedgerRules.Safe.SeedWalletLaws.found_hist
