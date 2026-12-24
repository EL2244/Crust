import Validator.ValidatorProofs.LedgerTrees
/-! What the executable ledger accepts is Valid, and each statement is bound to nx and nr. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
variable (c : Cfg) (net : Net) (g : Log)
structure FOk (ch : Chain) (e : ℕ) (F : FS) : Prop where
  len : F.recs.length = e
  nr : nrOf g c.pid F.recs.reverse = some F.nr
  whole : ∀ r ∈ F.recs, r.length = 136 + 64 * ntops r
  tops : ∀ f, f < e → Tops c ch f (F.recs.getD f [])
def AllF (ch : Chain) (a : Array FS) : Prop := ∀ e F, a[e]? = some F → FOk c g ch e F
structure Inv (s : LS) (ys : List Mined) : Prop where
  valid : Valid c s.ch ys
  low : ∀ m ∈ s.ch.mints, m.t < s.ch.len
  names : ∀ a ∈ s.ch.forms.flatMap (·.slots c), s.names.contains (c.era a.t, a.filed c)
  ids : ∀ i ∈ ys.flatMap (·.ids), s.ids.contains i
  fr : s.fr.length = 25 ∧ (s.ch.len ≤ 2 ^ 25 → Edge (s.ch.leaf c s.ch.len) 15 s.ch.len s.fr)
  anc : s.anc.size = s.ch.len + 1 ∧ ∀ i a, s.anc[i]? = some a → i ≤ 2 ^ 25 → a.1 = tn 23 (s.ch.leaf c i) 40 0
  files : s.files.size = min (c.era s.ch.len) 1023 + 1 ∧ AllF c g s.ch s.files
variable {c net g} {ch ch' : Chain}
theorem add_ok {e F r fw N F'} (k : FOk c g ch e F) (h : F.add g r fw N = some F') (t : Tops c ch e r) : FOk c g ch (e + 1) F' := by
  unfold FS.add at h
  split_ifs at h with u
  obtain ⟨z, a, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨by simp [k.len], by rw [List.reverse_concat, nrOf, k.nr, List.length_reverse]; exact a,
    List.forall_mem_append.2 ⟨k.whole, List.forall_mem_singleton.2 (not_not.1 u)⟩, fun f l' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 l' with v | rfl
  · rw [List.getD_append _ _ _ _ (k.len ▸ v)]; exact k.tops f v
  · rw [List.getD_append_right _ _ _ _ k.len.le, k.len, Nat.sub_self]; exact t
theorem push_ok {a a' fn n} (k : AllF c g ch a) (sz : a.size = n + 1) (h : push a fn = some a')
    (s : ∀ F F', FOk c g ch n F → fn F = some F' → FOk c g ch (n + 1) F') : AllF c g ch a' ∧ a'.size = n + 2 := by
  obtain ⟨F', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨F, b, h⟩ := Option.bind_eq_some_iff.1 h1
  rw [Array.back?_eq_getElem?, sz] at b
  refine ⟨fun e G u => ?_, by simp [sz]⟩
  rw [Array.getElem?_push] at u
  split_ifs at u with v
  · cases u; rw [v, sz]; exact s _ _ (k _ _ b) h
  · exact k _ _ u
theorem init_ok {s} (h : LS.init c g = some s) : c.Ok ∧ s.ch = ⟨0, [], []⟩ ∧ Inv c g s [] := by
  simp only [LS.init, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at h
  obtain ⟨ok, z, a, rfl⟩ := h
  have x : AllF c g ⟨0, [], []⟩ #[⟨[], z, zf 40 c.pid, 0⟩] := fun e F u => by
    cases e with
    | zero => cases u; exact ⟨rfl, a, nofun, nofun⟩
    | succ e => cases u
  refine ⟨ok, rfl, ⟨rfl, .nil, nofun, .nil, nofun, .nil, .nil, nofun, nofun⟩, nofun, nofun, nofun, ⟨rfl, fun _ => edge0 25 15 _⟩,
    ⟨rfl, fun i a u _ => ?_⟩, by simp [Cfg.era], x⟩
  cases i with
  | zero => cases u; exact (tn_emp 40 0).symm
  | succ e => cases u
theorem Derived.congr {x y i} (b : ∀ t < y.f.l, ch'.born c t = ch.born c t) (f : ∀ f < c.ix y.f.l, ch'.file c f = ch.file c f)
    (h : Derived c x ch y i) : Derived c x ch' y i :=
  {h with rt := leaf_congr b ▸ h.rt, recs := fun e l => Tops.congr (f e (h.nums.1 ▸ l)) (h.recs e l)}
/-- What is known of a mined form. -/
def Fine (c : Cfg) (net : Net) (g : Log) (ch : Chain) (y : Mined) : Prop := (y.f.Ok c ∧ y.f.t = ch.len) ∧
  ((∀ i ∈ y.ids, i.length = 38) ∧ (y.f.vbal < 0 → y.ids ≠ [])) ∧ (∀ i < (y.f.n + 1) / 2, ∃ x, y.st[i]? = some x ∧ Derived c x ch y i) ∧
  ∀ x ∈ y.st, x.Fits ∧ x.pid = c.pid ∧ Bound c net g x
theorem bound_eq {k : Core} {pre recs nx nr i sb ap dp} (co : coreOf c pre = k) :
    ({k.grp c net (k.m c) k.A pre recs nx nr i with stub := sb, as := ap, deps := dp} : Stmt) =
      {stmtOf c net pre recs nx nr i with stub := sb, as := ap, deps := dp} := by subst co; rfl
theorem mine_ok {s ys f x y} (I : Inv c g s ys) (h : mine c net g s f x = some y) : y.f = f ∧ Fine c net g s.ch y := by
  simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at h
  obtain ⟨⟨ok, t, t25⟩, an, ha, F, hF, z, -, d, hd, co, fit, ids, rfl⟩ := h
  have k := I.files.2 _ _ hF
  have tm := ok.time
  have rt := I.anc.2 _ _ ha (by omega)
  refine ⟨rfl, ⟨ok, t⟩, ids, fun i l => ⟨_, by rw [List.getElem?_map, List.getElem?_range l]; rfl, ?_⟩, fun u m => ?_⟩
  · have l : i < (f.n + 1) / 2 := l
    have as : ∀ j < (f.n + 1) / 2, f.as[j]? = some (f.as.getD j []) := fun j u => by
      rw [List.getD_eq_getElem _ _ (ok.len.1 ▸ u), List.getElem?_eq_getElem]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl, rfl, ⟨as i l, as (prev f.n i) (by unfold prev; split_ifs <;> omega)⟩, fun j u => ⟨?_, fun p v => ?_⟩, fun j u => ?_, rt, k.tops⟩
    · simp only [Core.grp]; split_ifs <;> omega
    · interval_cases j <;> simp [Stmt.nf, Core.grp]
    · have p : (c.pb f.l).toNat = 1 := p
      have v : 2 * i + j < f.n := v
      have n := ok.len.2.2
      rw [Bool.toNat_eq_one.1 p, if_pos rfl] at n
      have : f.nf[f.n + (2 * i + j)]? = some (f.nf.getD (1 * f.n + (2 * i + j)) []) := by
        rw [Nat.one_mul, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem]
      interval_cases j <;> simp only [Stmt.nf, Core.grp, p, this, v, lt_irrefl, if_true, if_false, one_ne_zero]
    · interval_cases j <;> simp only [Stmt.cm, Core.grp, if_true, if_false, one_ne_zero, List.getD_eq_getElem?_getD] <;> split <;> rename_i e <;> rw [e] <;> rfl
  · obtain ⟨⟨⟨a1, -, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩, b, -⟩, e⟩ := fit u m
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact ⟨⟨⟨a1, e, a3, a4, a5, a6, a7, a8, a9, a10, a11, k.len⟩, b, k.whole⟩, rfl, d.2, F.nr.2, hd, k.nr, rfl, bound_eq co⟩
theorem mines_ok {s ys} (I : Inv c g s ys) : ∀ {fs xs zs}, mines c net g s fs xs = some zs → zs.map (·.f) = fs ∧ ∀ y ∈ zs, Fine c net g s.ch y
  | [], _, _, h => by cases h; exact ⟨rfl, nofun⟩
  | _ :: _, [], _, h => nomatch h
  | f :: fs, x :: xs, _, h => by
    obtain ⟨y, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, b, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨congrArg₂ _ (mine_ok I a).1 (mines_ok I b).1, List.forall_mem_cons.2 ⟨(mine_ok I a).2, (mines_ok I b).2⟩⟩
theorem step_ok (ok : c.Ok) {s ys b s' k} (I : Inv c g s ys) (h : s.step c net g b = some (s', k)) : s.ch.add c b = some s'.ch ∧
    Inv c g s' (ys ++ k.ys) ∧ ∀ y ∈ k.ys, ∀ x ∈ y.st, (x.Fits ∧ x.pid = c.pid ∧ Bound c net g x) ∧ ∃ l ∈ k.lists, x ∈ l.1 := by
  simp (config := {maxSteps := 3000000}) only [LS.step, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const, Prod.mk.injEq] at h
  obtain ⟨cs, hc, ⟨⟨ms, fs⟩, r0⟩, hu, v, -, ⟨hm, hi⟩, names, hn, zs, hz, ids, hd, an, ha, r, hr, fl, hf, w, -, -, ls, hl, _, -, _, -, rfl, rfl⟩ := h
  obtain ⟨rfl, fine⟩ := mines_ok I hz
  have V := I.valid
  have ft : ∀ f ∈ zs.map (·.f), f.Ok c ∧ f.t = s.ch.len := List.forall_mem_map.2 fun y m => (fine y m).1
  have bn : ∀ t < s.ch.len, Chain.born c ⟨s.ch.len + 1, s.ch.mints ++ ms, s.ch.forms ++ zs.map (·.f)⟩ t = s.ch.born c t := fun t l => by
    simp only [Chain.born, List.filter_append]
    rw [List.filter_eq_nil_iff (l := ms) |>.2 fun m u => by have := hm m u; simp; omega,
      List.filter_eq_nil_iff (l := zs.map _) |>.2 fun m u => by have := ft m u; simp; omega, List.append_nil, List.append_nil]
  have fi : ∀ f < c.era s.ch.len, Chain.file c ⟨s.ch.len + 1, s.ch.mints ++ ms, s.ch.forms ++ zs.map (·.f)⟩ f = s.ch.file c f := fun t l => by
    simp only [Chain.file, List.filter_append]
    rw [List.filter_eq_nil_iff (l := zs.map _) |>.2 fun m u => by rw [(ft m u).2]; simp; omega, List.append_nil]
  obtain ⟨n1, n2⟩ := file1_ok _ _ hn I.names V.names
  obtain ⟨d1, d2, d3⟩ := once_ok _ hd
  obtain ⟨g1, g2⟩ := grow_ok hr I.fr.1 fun l => leaf_congr bn ▸ I.fr.2 l
  have low := I.low
  have old : AllF c g ⟨s.ch.len + 1, s.ch.mints ++ ms, s.ch.forms ++ zs.map (·.f)⟩ s.files := fun e F u =>
    have : e < s.files.size := (Array.getElem?_eq_some_iff.1 u).1
    have := I.files.1
    {I.files.2 e F u with tops := fun f l => ((I.files.2 e F u).tops f l).congr (fi f (by omega))}
  refine ⟨?_, ⟨⟨?_, ?_, ?_, List.flatMap_append ▸ n2, ?_, ?_, ?_, List.forall_mem_append.2 ⟨V.ids, fun y m => (fine y m).2.1⟩, fun y m i l => ?_⟩,
    List.forall_mem_append.2 ⟨fun m u => Nat.lt_succ_of_lt (low m u), fun m u => (hm m u).1.trans_lt (Nat.lt_succ_self _)⟩,
    List.flatMap_append ▸ n1, fun i m => (d1 i).2 ((List.mem_append.1 (List.flatMap_append ▸ m)).imp_left (I.ids i)), ⟨g1, fun l => (g2 l).1⟩,
    ⟨by have := I.anc.1; simp only [Array.size_push]; omega, fun i a u l => ?_⟩, ?_⟩,
    fun y m x u => ⟨(fine y m).2.2.2 x u, (cover_ok hl).1 x (List.mem_flatMap.2 ⟨y, m, u⟩)⟩⟩
  · show (cols b).bind (fun cs => ((rdBlk c s.ch.len b.length).run' cs).bind _) = _
    rw [hc, Option.bind_some, StateT.run', hu]; rfl
  · rw [List.map_append, ← V.forms]
  · exact List.pairwise_append.2 ⟨V.sorted, List.pairwise_of_forall_mem_list fun a u b v => ((ft a u).2.trans (ft b v).2.symm).le,
      fun a u b v => ((V.each a u).2.trans_eq (ft b v).2.symm).le⟩
  · exact List.forall_mem_append.2 ⟨fun f u => (V.each f u).imp_right Nat.lt_succ_of_lt, fun f u => (ft f u).imp_right fun e => e.trans_lt (Nat.lt_succ_self _)⟩
  · exact List.forall_mem_append.2 ⟨V.mints, fun m u => (hm m u).2⟩
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨V.places, .of_map Prod.snd (by rw [List.map_map]; exact hi ▸ List.nodup_range), ?_⟩
    rintro _ u _ v rfl
    obtain ⟨m, a, rfl⟩ := List.mem_map.1 u
    obtain ⟨m', b, e⟩ := List.mem_map.1 v
    exact (low m a).ne ((Prod.mk.inj e).1.symm.trans (hm m' b).1)
  · rw [List.flatMap_append]
    exact List.nodup_append.2 ⟨V.once, d2, fun a u b v e => d3 b v (e ▸ I.ids a u)⟩
  · have : (y.f.Ok c ∧ y.f.t ≤ s.ch.len) ∧ ∃ x, y.st[i]? = some x ∧ Derived c x s.ch y i := (List.mem_append.1 m).elim
      (fun m => ⟨(V.each _ (V.forms ▸ List.mem_map_of_mem m)).imp_right le_of_lt, V.st y m i l⟩) fun m => ⟨(fine y m).1.imp_right le_of_eq, (fine y m).2.2.1 i l⟩
    have tm := this.1.1.time.1.trans this.1.2
    exact this.2.imp fun x u => ⟨u.1, Derived.congr (fun t v => bn t (v.trans_le tm)) (fun f v => fi f (v.trans_le (ix_le tm))) u.2⟩
  · have := I.anc.1
    rw [Array.getElem?_push] at u
    split_ifs at u with e
    · cases u
      rw [show i = s.ch.len + 1 by omega] at l ⊢
      exact (g2 l).2
    · have : i < s.anc.size := (Array.getElem?_eq_some_iff.1 u).1
      rw [leaf_congr (ch := s.ch) fun t v => bn t (by omega)]
      exact I.anc.2 i a u l
  · have sz := I.files.1
    have er : c.era (s.ch.len + 1) = c.era s.ch.len + if (s.ch.len + 1) % c.E = 0 then 1 else 0 := by
      simp only [Cfg.era, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
    unfold shut at hf
    split_ifs at hf with u
    · obtain ⟨x, y⟩ := push_ok old (n := c.era s.ch.len) (by omega) hf fun F F' k h => by
        simp only [FS.close, bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, _, -, h⟩ := h
        exact add_ok k h (record_ok _)
      exact ⟨by rw [y, er, if_pos u.1]; omega, x⟩
    · cases hf
      exact ⟨by rw [sz, er]; split_ifs <;> omega, old⟩
theorem run_ok (ok : c.Ok) : ∀ (bs) {s ys s' ks}, Inv c g s ys → LS.run c net g s bs = some (s', ks) → bs.foldlM (Chain.add c) s.ch = some s'.ch ∧
    Inv c g s' (ys ++ ks.flatMap (·.ys)) ∧ ∀ k ∈ ks, ∀ y ∈ k.ys, ∀ x ∈ y.st, (x.Fits ∧ x.pid = c.pid ∧ Bound c net g x) ∧ ∃ l ∈ k.lists, x ∈ l.1
  | [], _, _, _, _, I, h => by cases h; exact ⟨rfl, by simpa using I, nofun⟩
  | b :: bs, s, ys, _, _, I, h => by
    obtain ⟨⟨s1, k⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨s2, ks⟩, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x, y, z⟩ := step_ok ok I a
    obtain ⟨x', y', z'⟩ := run_ok ok bs y u
    exact ⟨by rw [List.foldlM_cons, x]; exact x', by rwa [List.flatMap_cons, ← List.append_assoc], List.forall_mem_cons.2 ⟨z, z'⟩⟩
end ByteValidator.ExecLedger
namespace ByteValidator
/-- **The executable ledger.** -/
theorem ledgerV_all {c net g bs s ks} (h : ledgerV c net g bs = some (s, ks)) : (parse c bs = some s.ch ∧ c.Ok ∧ Valid c s.ch (ks.flatMap (·.ys))) ∧
    ∀ k ∈ ks, ∀ y ∈ k.ys, ∀ x ∈ y.st, (x.Fits ∧ x.pid = c.pid ∧ Bound c net g x) ∧ ∃ l ∈ k.lists, x ∈ l.1 := by
  obtain ⟨s0, a, b⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ok, e, I⟩ := ExecLedger.init_ok a
  obtain ⟨x, y, z⟩ := ExecLedger.run_ok ok bs I b
  exact ⟨⟨by rw [e] at x; exact x, ok, y.valid⟩, z⟩
theorem ledgerV_ok : ∀ c net g bs s ks, ledgerV c net g bs = some (s, ks) → (parse c bs = some s.ch ∧ c.Ok ∧ Valid c s.ch (ks.flatMap (·.ys))) ∧
    ∀ k ∈ ks, ∀ y ∈ k.ys, ∀ x ∈ y.st, Bound c net g x :=
  fun _ _ _ _ _ _ h => (ledgerV_all h).imp_right fun z k a y b x d => (z k a y b x d).1.2.2
end ByteValidator
#print axioms ByteValidator.ledgerV_ok
