import Ledger.PairCheck
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.List
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {ch : WChain}

theorem Base.ins_sp (B : Base P H ch) {x} (hx : x ∈ forms ch) {N} (m : N ∈ x.2.ins) :
    ∃ s ∈ x.2.spends, s.1 = N := by
  rw [← spends_fst fun j hj => (B.v x hx j hj).2.1] at m; exact List.mem_map.1 m
theorem Base.earlier (hP : P.Ok) (hH : Inj H) (B : Base P H ch) {x} (hx : x ∈ forms ch) {N}
    (m : N ∈ x.2.ins) : ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H := by
  obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
  obtain ⟨⟨a, Y, b, c⟩, _⟩ := B.spend hP hH hx hs
  exact ⟨_, b, a, c⟩
theorem Base.spent_made (hP : P.Ok) (hH : Inj H) (B : Base P H ch) {N} (m : N ∈ spent ch) :
    N.tri H ∈ made H ch := by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  obtain ⟨y, hy, _, c⟩ := B.earlier hP hH hx m
  exact mem_made.2 ⟨y, hy, c⟩
def OneBirth (H : Hash Nat) (ch : WChain) (h : Nat) : Prop := ∀ x ∈ forms ch, ∀ y ∈ forms ch,
  x.1 < h → y.1 < h → x.1 ≠ y.1 → ¬ SamePsi H x.2 y.2
theorem sp_sorted (ch : WChain) : (sp ch).Pairwise fun a b => a.1.1 ≤ b.1.1 := by
  rw [sp, List.pairwise_flatMap]
  refine ⟨fun x _ => by simp [List.pairwise_map, List.pairwise_of_forall], (forms_sorted ch).imp ?_⟩
  intro x y h a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; exact h
theorem spent_once_step (hP : P.Ok) (hH : Inj H) (B : Base P H ch) {h} (A : OneBirth H ch h) :
    (sp ch).Pairwise fun a b => b.1.1 ≤ h → a.2.1 ≠ b.2.1 := by
  refine ((B.spend_window_base hP hH).and (sp_sorted ch)).imp_of_mem fun {a b} ha hb ⟨l, le⟩ hh e => ?_
  obtain ⟨ha, ha'⟩ := mem_sp.1 ha; obtain ⟨hb, hb'⟩ := mem_sp.1 hb
  obtain ⟨⟨a1, X, a2, a3⟩, _⟩ := B.spend hP hH ha ha'
  obtain ⟨⟨b1, Y, b2, b3⟩, _⟩ := B.spend hP hH hb hb'
  have l := l (by rw [e])
  have : index P a.2.2.π = index P b.2.2.π := by
    by_contra c
    exact A _ a2 _ b2 (by simp only; omega) (by simp only; omega) c ⟨_, a3, _, b3, by rw [e]⟩
  have : b.2.2.birth P ≤ a.1.1 / P.E := Nat.div_le_div_right (by omega)
  omega
theorem unshared_step (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {h} (A : OneBirth H ch h) :
    (forms ch).Pairwise fun x y => y.1 ≤ h → ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) := by
  have B := W.1.base hP hH
  have b := spent_once_step hP hH B A
  rw [sp, List.pairwise_flatMap] at b
  have n := W.2
  rw [N6, forms_pub, List.pairwise_map] at n
  refine (b.2.and n).imp_of_mem fun {x y} hx hy ⟨b, n⟩ hh s => ?_
  rcases (ring_sharing hP hH _ _ _ _ (W.1.ring hx) (W.1.ring hy) s).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
  · obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
    obtain ⟨s', hs', rfl⟩ := B.ins_sp hy m'
    exact b _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hs') hh ((Full.cm_inj hH).1 e)
  · exact n a e
theorem SamePsi.symm {X Y} : SamePsi H X Y → SamePsi H Y X := fun ⟨t, a, u, b, e⟩ => ⟨u, b, t, a, e.symm⟩
theorem oneBirth (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) (h) : OneBirth H ch h := by
  induction h with
  | zero => intro _ _ _ _ h; omega
  | succ h ih =>
    have c : (forms ch).Pairwise fun x y => x.1 < h + 1 → y.1 < h + 1 → x.1 ≠ y.1 → ¬ SamePsi H x.2 y.2 :=
      (unshared_step hP hH W ih).imp fun c _ b _ s => c (by omega) (.inl s)
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    rcases Nat.lt_trichotomy i j with l | rfl | l
    · exact List.pairwise_iff_getElem.1 c i j hi hj l
    · exact fun _ _ n => absurd rfl n
    · exact fun a b n s => List.pairwise_iff_getElem.1 c j i hj hi l b a n.symm s.symm
theorem Wd.far (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) :
    (forms ch).Pairwise fun x y => ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) :=
  (unshared_step hP hH W (oneBirth hP hH W ch.length)).imp_of_mem fun _ hy c => c (forms_lt hy).le
theorem Wd.spent_nodup (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : (spent ch).Nodup := by
  have B := W.1.base hP hH
  rw [← B.sp_spent]
  exact List.pairwise_map.2 ((spent_once_step hP hH B (oneBirth hP hH W ch.length)).imp_of_mem
    fun _ hb c => c (forms_lt (mem_sp.1 hb).1).le)
theorem snd_sub (l : List (Nat × Nat)) : (l.map (·.2)).Sublist (l.flatMap fun p => [p.1, p.2]) := by
  induction l with
  | nil => simp
  | cons a l ih => exact (ih.cons_cons _).cons _
theorem Ring.change_psi (hP : P.Ok) {an Y} (h : Ring P H an Y) : ∃ a, Y.change.ψ = H .cell a :=
  ⟨_, (h.desc (j := Y.eff.c - 1) (by have := h.1.c_pos hP; omega)).symm⟩
theorem Ring.makes_nodup (hP : P.Ok) (hH : Inj H) {an Y} (h : Ring P H an Y)
    (n : ((Y.outs H).map (·.ψ)).Nodup) : ((Y.makes H).map (·.ψ)).Nodup := by
  rw [WForm.makes, List.map_append, List.nodup_append]
  refine ⟨n, by simp, fun a ha b hb e => ?_⟩
  obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, e1⟩ := outs_pad m
  obtain ⟨y, e2⟩ := h.change_psi hP
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  rw [hb, e1, e2, hH.eq] at e; simp at e
theorem Wd.psi_nodup (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : ((made H ch).map (·.ψ)).Nodup := by
  rw [made, List.map_flatMap, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun x hx => (W.1.ring hx).makes_nodup hP hH ?_, (W.far hP hH).imp fun c a ha b hb e => ?_⟩
  · have n := (W.1.1.2.2.1 _ (mem_pub hx)).2.2
    have s := (PairsOk.outs_sub ((W.1.ring hx).pairs hP)).map (·.2)
    rw [List.map_map] at s
    exact (List.nodup_append.1 n).1.sublist (s.trans (snd_sub _))
  · obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha; obtain ⟨u, m', rfl⟩ := List.mem_map.1 hb
    exact c (.inl ⟨t, m, u, m', e⟩)
theorem Wd.psi_inj (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {t u} (a : t ∈ made H ch) (b : u ∈ made H ch)
    (e : t.ψ = u.ψ) : t = u := List.inj_on_of_nodup_map (W.psi_nodup hP hH) a b e
theorem Wd.mk_inj (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {N N' : Full Nat} (a : N.tri H ∈ made H ch)
    (b : N'.tri H ∈ made H ch) (e : N.mk' H = N'.mk' H) : N = N' :=
  (Full.tri_inj hH).1 (W.psi_inj hP hH a b ((Full.mk_inj hH).1 e).2.2.2)
theorem Wd.apart (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : Apart H ch.pub := by
  rw [Apart, forms_pub, List.pairwise_map]
  exact (W.far hP hH).imp fun c => ⟨fun e => c (.inr (.inr e)), fun a m m' => c (.inr (.inl ⟨a, m, m'⟩))⟩

theorem val_perm {α} {v : α → Nat} {a b : List α} (h : a.Perm b) : val v a = val v b := by
  unfold val; rw [(h.map v).sum_nat]
theorem val_subperm {α} {v : α → Nat} {a b : List α} (h : a.Subperm b) : val v a ≤ val v b := by
  obtain ⟨l, p, s⟩ := h
  rw [← val_perm p]; unfold val
  exact Int.ofNat_le.2 ((s.map v).sum_le_sum fun _ _ => Nat.zero_le _)
theorem val_split {α} (v : α → Nat) (p : α → Bool) (l : List α) :
    val v l = val v (l.filter p) + val v (l.filter (!p ·)) := by
  rw [← val_append]; exact (val_perm (List.filter_append_perm p l)).symm
theorem val_tri (l : List (Full Nat)) : val (·.v) (l.map (·.tri H)) = val (·.v) l := by
  unfold val; rw [List.map_map]; rfl
theorem bal_sum {l : List (Nat × WForm)} (h : ∀ x ∈ l, Bal H x.2 ∧ x.2.fee ≤ x.2.last.w) :
    (l.map fun x => x.2.eff.vb + (x.2.fee : Int)).sum =
      val (·.v) (l.flatMap (·.2.ins)) - val (·.v) (l.flatMap (·.2.makes H)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, c⟩ := h x (by simp)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, val_append, WForm.makes, val_cons, val_nil,
      ih fun y hy => h y (by simp [hy]), WForm.change]
    unfold Bal at b; omega
theorem pool_eq (h : ∀ x ∈ forms ch, Bal H x.2 ∧ x.2.fee ≤ x.2.last.w) :
    pool ch.pub = val (·.v) (made H ch) - val (·.v) (spent ch) := by
  have := bal_sum h
  rw [pool, forms_pub, List.map_map]; unfold made spent
  simp only [Function.comp_def]; omega
theorem WitV.balfee (hP : P.Ok) (hH : Inj H) (W : WitV P H ch) (x) (hx : x ∈ forms ch) :
    Bal H x.2 ∧ x.2.fee ≤ x.2.last.w :=
  ⟨(W.ring hx).bal hP hH, ((W.ring hx).last hP).1.trans ((W.ring hx).last hP).2.1⟩
theorem mem_unspent (hH : Inj H) {t} : t ∈ unspent H ch ↔ t ∈ made H ch ∧ t ∉ (spent ch).map (·.tri H) := by
  simp [unspent, Full.cm, Tri.cm_inj hH]
/-- made notes are the unspent and the spent ones -/
theorem Wd.made_perm (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) :
    (made H ch).Perm (unspent H ch ++ (spent ch).map (·.tri H)) := by
  have n := (W.psi_nodup hP hH).of_map
  refine (List.filter_append_perm _ _).symm.trans (List.Perm.append_left _ ?_)
  refine (List.perm_ext_iff_of_nodup (n.filter _) ((W.spent_nodup hP hH).map
    fun _ _ e => (Full.tri_inj hH).1 e)).2 fun t => ?_
  simp only [List.mem_filter, List.mem_map, Full.cm, Tri.cm_inj hH, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_not, and_iff_right_iff_imp]
  rintro ⟨N, m, rfl⟩; exact (W.1.base hP hH).spent_made hP hH m
theorem Base.not_spent (B : Base P H ch) {N} (c : Credited P H ch.pub N) : N ∉ spent ch := fun m => by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  exact c.2 _ (mem_shown.2 ⟨_, mem_pub hx, _, (B.pairs x hx).mem.2 (.inl ⟨N, m, rfl⟩), rfl⟩) rfl
theorem Wd.pool (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : pool ch.pub = val (·.v) (unspent H ch) := by
  rw [pool_eq (W.1.balfee hP hH), val_perm (W.made_perm hP hH), val_append, val_tri]; omega
theorem Wd.covers (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) (Ns) : Covers P H ch.pub Ns := fun c n => by
  have B := W.1.base hP hH
  rw [W.pool hP hH, ← val_tri (H := H)]
  refine val_subperm (List.Nodup.subperm (n.of_map.map fun _ _ e => (Full.tri_inj hH).1 e) fun t m => ?_)
  obtain ⟨N, m', rfl⟩ := List.mem_map.1 m
  refine (mem_unspent hH).2 ⟨(B.leaf_iff hH).1 (c N m').1, fun s => ?_⟩
  obtain ⟨N', s, e⟩ := List.mem_map.1 s
  exact B.not_spent (c N m') ((Full.tri_inj hH).1 e ▸ s)
theorem Wd.mk_nodup (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : ((spent ch).map (·.mk' H)).Nodup :=
  have B := W.1.base hP hH
  (W.spent_nodup hP hH).map_on fun _ a _ b e =>
    W.mk_inj hP hH (B.spent_made hP hH a) (B.spent_made hP hH b) e
theorem supply_ok (hP : P.Ok) (hH : Inj H) (ch : WChain) (Ns) : SupplyForm P H ch Ns := fun W =>
  have B := W.1.base hP hH
  ⟨B.bal, fun _ hx _ m => B.earlier hP hH hx m,
    ⟨(W.spent_nodup hP hH).map fun _ _ e => (Full.cm_inj hH).1 e, W.mk_nodup hP hH⟩,
    ⟨W.psi_nodup hP hH, (W.psi_nodup hP hH).of_map.map fun _ _ e => (Tri.cm_inj hH).1 e⟩,
    W.apart hP hH, W.pool hP hH, W.covers hP hH Ns⟩

theorem distinct_nullifiers (hP : P.Ok) (hH : Inj H) (ch : WChain) (N N' f f') : DistinctNullifiers P H ch N N' f f' :=
  fun W a b n e => have B := W.1.base hP hH
  n (by rw [W.mk_inj hP hH ((B.leaf_iff hH).1 a) ((B.leaf_iff hH).1 b) ((Full.nf_inj hH).1 e).1])
/-- the shown nullifiers, by membership -/
theorem Wd.shown_nf (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {N : Full Nat} (a : N.tri H ∈ made H ch)
    {x} (hx : x ∈ forms ch) {f} (m : N.nf H f ∈ x.2.shows) : N ∈ x.2.ins := by
  have B := W.1.base hP hH
  obtain ⟨N', m, e⟩ := (B.pairs x hx).nf hH m
  rwa [W.mk_inj hP hH a (B.spent_made hP hH (mem_spent.2 ⟨x, hx, m⟩)) e]
theorem Wd.credited_iff (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {N : Full Nat} :
    Credited P H ch.pub N ↔ N.tri H ∈ made H ch ∧ N ∉ spent ch := by
  have B := W.1.base hP hH
  refine ⟨fun c => ⟨(B.leaf_iff hH).1 c.1, B.not_spent c⟩, fun c => ⟨(B.leaf_iff hH).2 c.1, fun a ha e => ?_⟩⟩
  obtain ⟨y, hy, p, hp, rfl⟩ := mem_shown.1 ha
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  exact c.2 (mem_spent.2 ⟨x, hx, W.shown_nf hP hH c.1 hx (mem_shows.2 ⟨p, hp, .inl e⟩)⟩)
theorem PairsOk.get {Y : WForm} (h : PairsOk H Y) {i : Nat} {p} (hp : Y.pairs[i]? = some p) :
    ∃ j < Y.eff.c, ∃ a ∈ (Y.v j).acts, Y.acts[i]? = some a ∧ p = a.pair H (Y.v j).ρ Y.e := by
  let L := (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map fun a => (a, j)
  have a : Y.pairs = L.map fun x => x.1.pair H (Y.v x.2).ρ Y.e := by
    rw [h]; simp [L, List.map_flatMap, Function.comp_def]
  have b : Y.acts = L.map (·.1) := by simp [L, WForm.acts, List.map_flatMap, Function.comp_def]
  rw [a, List.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨x, hx, e⟩ := hp
  have m := List.mem_of_getElem? hx
  simp only [L, List.mem_flatMap, List.mem_range, List.mem_map] at m
  obtain ⟨j, hj, a, ha, rfl⟩ := m
  exact ⟨j, hj, a, ha, by rw [b, List.getElem?_map, hx]; rfl, e.symm⟩
theorem nf_ok (hP : P.Ok) (hH : Inj H) (ch : WChain) (N f) : NullifierOnlySpend P H ch N f := by
  intro W l x hx i p hp e
  have B := W.1.base hP hH
  obtain ⟨j, hj, a, ha, g, rfl⟩ := (B.pairs x hx).get hp
  cases a with
  | spend N' θ =>
    have : N'.mk' H = N.mk' H := e.elim (fun e => ((Full.nf_inj hH).1 e).1) fun e => ((Full.nf_inj hH).1 e).1
    rw [← W.mk_inj hP hH (B.spent_made hP hH (mem_spent.2 ⟨x, hx, mem_Yins.2 ⟨j, hj,
      Cell.mem_ins.2 ⟨θ, ha⟩⟩⟩)) ((B.leaf_iff hH).1 l) this]
    exact ⟨θ, g⟩
  | out => simp [Act.pair, Act.tri, Tri.cm, Full.nf, hH.eq] at e
theorem AtAnchor.made (hP : P.Ok) (hH : Inj H) (W : WitV P H ch) {ℓ Y} (A : AtAnchor P H ch ℓ Y) {N}
    (m : N ∈ Y.ins) : N.tri H ∈ made H ch := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  have v := A.2.2 j hj
  rw [← List.map_fst_zip v.2.2.2.2.2.2.1.1.ge] at m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  obtain ⟨⟨_, X, a, b⟩, _⟩ := (birth_order hP hH ch ℓ _ _ W A.1 rfl v).2 s hs
  exact mem_made.2 ⟨_, a, b⟩
theorem outs_makes {Y : WForm} {t} (m : t ∈ Y.outs H) : t ∈ Y.makes H := List.mem_append_left _ m
/-- a common word is a nullifier of both, or comes from one ψ -/
theorem meets_cases (hH : Inj H) {X Y : WForm} (a : PairsOk H X) (b : PairsOk H Y)
    (m : Meets X.toForm Y.toForm) : (∃ N ∈ Y.ins, ∃ f, N.nf H f ∈ X.shows) ∨ SamePsi H X Y := by
  obtain ⟨w, m, m'⟩ := m
  rcases b.shows.1 m' with ⟨N, n, rfl | rfl⟩ | ⟨t, n, e⟩
  · exact .inl ⟨N, n, _, m⟩
  · exact .inl ⟨N, n, _, m⟩
  · right
    rcases a.shows.1 m with ⟨N, _, rfl | rfl⟩ | ⟨u, k, rfl | rfl⟩
    · exact (e.elim (nf_ne_cm hH) (nf_ne_out hH n)).elim
    · exact (e.elim (nf_ne_cm hH) (nf_ne_out hH n)).elim
    · exact ⟨u, outs_makes k, t, outs_makes n, e.elim (fun e => by rw [(Tri.cm_inj hH).1 e])
        fun e => (cm_ne_out hH n e).elim⟩
    · exact ⟨u, outs_makes k, t, outs_makes n, e.elim (fun e => (cm_ne_out hH k e.symm).elim) id⟩
theorem no_preemption (hP : P.Ok) (hH : Inj H) (ch : WChain) (ℓ Y) : NoPreemption P H ch ℓ Y := by
  intro W A x hx m
  have s : SamePsi H x.2 Y → (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id) := fun s => by
    rcases (ring_sharing hP hH _ _ _ _ (W.1.ring hx) A.2 (.inl s)).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
    · exact .inl ⟨N', m', (Full.cm_inj hH).1 e ▸ m⟩
    · exact .inr ⟨e ▸ a, e⟩
  rcases m with m | m
  · rcases meets_cases hH ((W.1.ring hx).pairs hP) (A.2.pairs hP) m with ⟨N, n, f, m⟩ | m
    · exact .inl ⟨N, n, W.shown_nf hP hH (A.made hP hH W.1 n) hx m⟩
    · exact s m
  · exact s m
theorem public_no_meet (hP : P.Ok) (hH : Inj H) (ch : WChain) (ℓ Y) : PublicNoMeet P H ch ℓ Y := by
  intro W A c u y hy m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases no_preemption hP hH ch ℓ Y W A x hx (.inl m) with ⟨N, a, b⟩ | ⟨a, b⟩
  · exact (W.1.base hP hH).not_spent (c N a) (mem_spent.2 ⟨x, hx, b⟩)
  · exact u.elim a fun u => u _ hy b
end PrunedLedger
