import Games.N000012.Privacy
/-! Privacy, note 000012: in the model of the logged design a play depends on finitely many points of the random function. -/
open Sylvanite PrivacyGame Filter
noncomputable section
namespace Games.N000012.Privacy
variable {ι α β : Type}

/-- The functions that agree with `ω` at enough points. -/
def near (ω : ι → ℕ) : Filter (ι → ℕ) where
  sets := {A | ∃ l : List ι, ∀ ω', (∀ x ∈ l, ω' x = ω x) → ω' ∈ A}
  univ_sets := ⟨[], fun _ _ => trivial⟩
  sets_of_superset := by rintro _ _ ⟨l, h⟩ s; exact ⟨l, fun x e => s (h x e)⟩
  inter_sets := fun ⟨l, h⟩ ⟨l', h'⟩ => ⟨l ++ l', fun _ e => ⟨h _ fun x m => e x (by simp [m]), h' _ fun x m => e x (by simp [m])⟩⟩

/-- The value of `f` at `ω` is fixed by finitely many values of `ω`. -/
abbrev Steady (ω : ι → ℕ) (f : (ι → ℕ) → α) : Prop := ∀ᶠ ω' in near ω, f ω' = f ω

theorem Steady.at (ω : ι → ℕ) (x : ι) : Steady ω (· x) := ⟨[x], fun _ e => e x (by simp)⟩

theorem Steady.all {ω : ι → ℕ} {g : β → (ι → ℕ) → α} (h : ∀ b, Steady ω (g b)) (l : List β) : ∀ᶠ ω' in near ω, ∀ b ∈ l, g b ω' = g b ω :=
  l.finite_toSet.eventually_all.2 fun b _ => h b

theorem Steady.const {ω : ι → ℕ} {a : α} : Steady ω fun _ => a := .of_forall fun _ => rfl

theorem Steady.then {ω : ι → ℕ} {f : (ι → ℕ) → β} (g : β → (ι → ℕ) → α) (hf : Steady ω f) (hg : ∀ b, Steady ω (g b)) : Steady ω fun ω => g (f ω) ω := by
  filter_upwards [hf, hg (f ω)] with ω' a b; rw [a, b]

theorem Steady.comp {ω : ι → ℕ} {f : (ι → ℕ) → β} (g : β → α) (hf : Steady ω f) : Steady ω fun ω => g (f ω) := hf.mono fun _ => congrArg g

theorem Steady.pair {ω : ι → ℕ} {f : (ι → ℕ) → α} {g : (ι → ℕ) → β} (hf : Steady ω f) (hg : Steady ω g) : Steady ω fun ω => (f ω, g ω) := by
  filter_upwards [hf, hg] with ω' a b; rw [a, b]

theorem Steady.cons {ω : ι → ℕ} {f : (ι → ℕ) → α} {g} (hf : Steady ω f) (hg : Steady ω g) : Steady ω fun ω => f ω :: g ω :=
  (hf.pair hg).comp fun p => p.1 :: p.2

theorem Steady.map {ω : ι → ℕ} {g : (ι → ℕ) → β → α} (h : ∀ b, Steady ω (g · b)) (l : List β) : Steady ω fun ω => l.map (g ω) :=
  (Steady.all h l).mono fun _ => List.map_congr_left

theorem Steady.foldl {ω : ι → ℕ} {g : (ι → ℕ) → α → β → α} (h : ∀ s b, Steady ω (g · s b)) (l : List β) (s) : Steady ω fun ω => l.foldl (g ω) s := by
  induction l generalizing s with
  | nil => exact .of_forall fun _ => rfl
  | cons b l ih => filter_upwards [h s b, ih (g ω s b)] with ω' a c; rw [List.foldl_cons, a, c]; rfl

/-- By compactness, one list of points serves for all functions with values below `N`. -/
theorem exists_list {N : ℕ} {f : (ι → ℕ) → α} (h : ∀ ω, Steady ω f) :
    ∃ l : List ι, ∀ ω ω' : ι → Fin N, (∀ x ∈ l, ω x = ω' x) → f (fun x => ω x) = f fun x => ω' x := by
  choose l hl using fun ω : ι → Fin N => h fun x => ω x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun ω : ι → Fin N => {ω' | ∀ x ∈ l ω, ω' x = ω x}) (fun ω => by
    simp only [Set.setOf_forall]
    exact (l ω).finite_toSet.isOpen_biInter fun x _ => (isOpen_discrete {ω x}).preimage (continuous_apply (A := fun _ => Fin N) x))
    fun ω _ => Set.mem_iUnion.2 ⟨ω, fun _ _ => rfl⟩
  refine ⟨t.toList.flatMap l, fun ω ω' e => ?_⟩
  obtain ⟨c, hc, m⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ ω))
  exact (hl c _ fun x hx => congrArg _ (m x hx)).trans (hl c _ fun x hx => congrArg _
    ((e x (List.mem_flatMap.2 ⟨c, Finset.mem_toList.2 hc, hx⟩)).symm.trans (m x hx))).symm

variable {G : Sig} {S : PrivacyGame.Scheme G} {ω : G.ι → ℕ}

/-- Each run of the algorithm reads finitely many points. -/
def Reads (ω : G.ι → ℕ) (m : Alg G α) : Prop := ∀ t L ws B, Steady ω (m · t L ws B)

structure Finitary (S : PrivacyGame.Scheme G) (ω : G.ι → ℕ) : Prop where
  new : ∀ L w, Steady ω (S.new · L w)
  addr : Reads ω S.addr
  wake : Reads ω S.wake
  pay : ∀ y p, Reads ω (S.pay y p)
  redo : ∀ y, Reads ω (S.redo y)
  take : ∀ x, Reads ω (S.take x)
  ask : ∀ x lo hi, Reads ω (S.ask x lo hi)
  hear : ∀ s y, Reads ω (S.hear s y)
  serve : ∀ z, Reads ω (S.serve z)
  build : ∀ k l, Reads ω (S.build k l)
  valid : ∀ b L B, Steady ω (S.valid b · L B)
  has : ∀ b x L B, Steady ω (S.has b x · L B)
  call : ∀ c L B, Steady ω (S.call c · L B)

variable (h : Finitary S ω)
include h

theorem steady_run (C σ ws) {m : Alg G α} (hm : Reads ω m) : Steady ω (Priv.run S · C σ ws m) := by
  filter_upwards [Steady.all (h.new C.L) ws, hm C.t C.L (ws.map fun w => ((σ.wal w).getD (S.new ω C.L w), (σ.took.filter (·.2.1 = w)).map (·.2.2))) σ.box]
    with ω' a b
  simp only [Priv.run]
  rw [List.map_congr_left fun w hw => by rw [a w hw], b]
  congr; funext w; split
  · rw [a w ‹_›]
  · rfl

theorem steady_take (C σ k w x) : Steady ω (Priv.take S · C σ k w x) := by
  filter_upwards [steady_run h C σ [w] (h.take x)] with ω' a; simp only [Priv.take, a]

theorem steady_exec (b C σ i) : Steady ω (Priv.exec S · b C σ i) := by
  simp only [Priv.exec]
  cases e : Priv.alg S C σ i with
  | none => exact .of_forall fun _ => rfl
  | some m =>
    refine steady_run h _ _ _ ?_
    unfold Priv.alg at e
    split at e
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; obtain ⟨_, -, _, -, rfl⟩ := e; exact h.pay _ _
    · cases e; exact h.redo _
    · cases e; exact h.wake
    · cases e; exact h.ask _ _ _
    · simp only [Option.map_eq_some_iff] at e; obtain ⟨_, -, rfl⟩ := e; exact h.ask _ _ _
    · cases e

theorem steady_land (b C σ x) : Steady ω (land S · b C σ x) := by
  simp only [land]
  cases C.pays.lookup x.1.u with
  | none => exact .of_forall fun _ => rfl
  | some p =>
    have step (σ : Priv G) (o : (ℕ × Bool × (G.Adr ⊕ ℕ) × ℕ) × G.Opn) : Steady ω fun ω => (((C.K b).adr.lookup o.1.2.2.1).bind fun w =>
        (σ.res o.1.2.2.1).map fun a => (σ.take S ω C (.slot x.1.u o.1.1) w (a, o.2)).2).getD σ := by
      cases (C.K b).adr.lookup o.1.2.2.1 <;> cases σ.res o.1.2.2.1 <;> try exact .of_forall fun _ => rfl
      exact (steady_take h C σ _ _ _).mono fun _ => congrArg Prod.snd
    filter_upwards [steady_take h C σ (.rest x.1.u) (p b).w x.2.rest, Steady.foldl step (((p b).outs.zip x.2.ops).filter (·.1.2.1))
      (σ.take S ω C (.rest x.1.u) (p b).w x.2.rest).2] with ω' a c
    simp only [Option.elim, a]; exact c

theorem steady_answer (E b C σ q) : Steady ω (answer E S · b C σ q) := by
  cases q with
  | seen i β =>
    simp only [answer]; split
    · filter_upwards [steady_run h C σ [_] h.addr] with ω' a; rw [a]
    · filter_upwards [steady_exec h b C σ (i b)] with ω' a; rw [a]
  | unseen d i =>
    have step (σ : Priv G) (z) : Steady ω fun ω => (σ.run S ω C [] (S.serve z)).1.elim (σ.run S ω C [] (S.serve z)).2 fun y =>
        ((σ.run S ω C [] (S.serve z)).2.run S ω C ((C.K b).who i) (S.hear C.t y)).2 := by
      have := Steady.all (fun y => steady_run h C (σ.run S ω C [] (S.serve z)).2 ((C.K b).who i) (h.hear C.t y)) (σ.run S ω C [] (S.serve z)).1.toList
      filter_upwards [steady_run h C σ [] (h.serve z), this] with ω' a c
      rw [a]
      cases e : (σ.run S ω C [] (S.serve z)).1 with
      | none => rfl
      | some y => exact congrArg (·.2) (c y (by simp [e]))
    filter_upwards [steady_exec h b C σ i, Steady.foldl step ((σ.exec S ω b C i).1.elim [] (·.reqs)) (σ.exec S ω b C i).2,
      Steady.all (fun w => steady_run h C σ [w] h.addr) ((C.K b).who i)] with ω' a c e
    cases i <;> simp only [answer, Ins.ver, a] at c ⊢
    case addr w => rw [e w (by simp [Book.who])]
    all_goals first | rfl | rw [c]
  | build k x β =>
    simp only [answer]
    cases (x b).mapM σ.find with
    | none => exact .of_forall fun _ => rfl
    | some l => filter_upwards [steady_run h C σ [] (h.build k (l.map (·.map id (·.2.up))))] with ω' a; simp only [Option.elim, a]
  | hear s y => filter_upwards [steady_run h C σ _ (h.hear s y)] with ω' a; simp only [answer]; rw [a]
  | give a x =>
    simp only [answer]
    cases (C.K b).adr.lookup (.inl a) with
    | none => exact .of_forall fun _ => rfl
    | some w => filter_upwards [steady_take h C σ (.given C.t) w (a, x)] with ω' a; simp only [Option.elim, a]
  | block B =>
    let pick (ω : G.ι → ℕ) := (((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·)).filterMap fun u =>
      σ.ups.find? fun x => x.1.u = u && x.1.form E ∈ C.forms && S.has B x.2.up ω C.L σ.box
    have p : Steady ω pick := by
      filter_upwards [Steady.all (fun x : Ver × Made G => h.has B x.2.up C.L σ.box) σ.ups] with ω' a
      exact congrArg (List.filterMap · _) (funext fun u => List.find?_congr fun x hx => by rw [a x hx])
    filter_upwards [h.valid B C.L σ.box, p, Steady.foldl (steady_land h b { C with L := C.L ++ [B] }) (pick ω) σ] with ω' a c d
    change (if S.valid B ω' C.L σ.box then (Ans.joined ((pick ω').map _), (pick ω').foldl _ σ) else _) =
      if S.valid B ω C.L σ.box then (Ans.joined ((pick ω).map _), (pick ω).foldl _ σ) else _
    rw [a, c, d]

theorem steady_game (E vmax X b) (A : Adv G) (C σ) : Steady ω (game E vmax S X · b A C σ) := by
  induction A generalizing C σ with
  | out => exact .of_forall fun _ => rfl
  | call c k ih => filter_upwards [h.call c C.L σ.box, ih (S.call c ω C.L σ.box).1 C { σ with box := (S.call c ω C.L σ.box).2 }] with ω' a e; simp only [game, a, e]
  | query q k ih =>
    let r := if C.allows E vmax X q then answer E S ω b C σ q else (.refused, σ)
    filter_upwards [steady_answer h E b C σ q, ih r.1 (C.after E q r.1) r.2] with ω' a e
    simp only [game, a]; exact e

omit h
/-- If each algorithm reads finitely many points, programs that compute the plays exist. -/
theorem Finitary.plays {N : ℕ} [NeZero N] (h : ∀ ω, Finitary S ω) (E vmax X) (A : Adv G) : ∃ d, Plays (N := N) E vmax S X A d := by
  choose l hl using fun b => exists_list (N := N) fun ω => steady_game (h ω) E vmax X b A .init ⟨fun _ => none, S.box, [], [], []⟩
  exact exists_plays E vmax S X A (l false ++ l true) fun b ω ω' e => hl b ω ω' fun x m => e x (by cases b <;> simp [m])

section logged
open PrunedLedger Hide Logged
variable {ω : K Tag ℕ → ℕ} {P : Par} {U : ℕ}

theorem Steady.call {t} {f : (K Tag ℕ → ℕ) → List ℕ} (h : Steady ω f) : Steady ω fun ω => ω (.call t (f ω)) :=
  .then (fun a ω => ω (.call t a)) h fun _ => .at ..

theorem steady_pk (sk k) : Steady ω fun ω => pk (Ho ω) sk k := by
  unfold pk nk; repeat' first | exact .const | apply Steady.call | apply Steady.cons
theorem steady_nf (sk x f) : Steady ω fun ω => Logged.nf (Ho ω) sk x f := by
  unfold Logged.nf nk; repeat' first | exact .const | apply Steady.call | apply Steady.cons
theorem steady_coin (z r i) : Steady ω fun ω => Logged.coin (Ho ω) z r i := .at ..
theorem steady_cm (x : Note ℕ) : Steady ω fun ω => (x.tri (Ho ω)).cm (Ho ω) := by
  unfold Tri.cm Note.tri; repeat' first | exact .const | apply Steady.call | apply Steady.cons
theorem steady_B (e : Ent ℕ) (g) : Steady ω fun ω => e.B (Ho ω) g := by
  unfold Ent.B Ent.body; simp only [List.cons_append]
  repeat' first | exact .const | exact steady_pk .. | apply Steady.call | apply Steady.cons
theorem steady_ψ (e : Ent ℕ) (q) : Steady ω fun ω => e.ψ (Ho ω) q := .call (.cons .const (.map (steady_B e) _))
theorem steady_out (e : Ent ℕ) (q) : Steady ω fun ω => e.out (Ho ω) q :=
  ((steady_ψ e (q + 1)).pair (steady_coin e.z 3 (q + 1))).comp fun p => (⟨_, _, p.1, p.2⟩ : Note ℕ)
theorem steady_change (e : Ent ℕ) (f) : Steady ω fun ω => e.change (Ho ω) f :=
  ((steady_pk e.sk 0).pair ((steady_ψ e 0).pair (steady_coin e.z 3 0))).comp fun p => (⟨p.1, _, p.2.1, p.2.2⟩ : Note ℕ)

theorem steady_word (e : Ent ℕ) (r f k) : Steady ω fun ω => e.word (Ho ω) r f k := by
  cases k with
  | B g => exact steady_B ..
  | out q => exact .then (fun x ω => (x.tri (Ho ω)).cm (Ho ω)) (steady_out e q) steady_cm
  | chg => exact .then (fun x ω => (x.tri (Ho ω)).cm (Ho ω)) (steady_change e f) steady_cm
  | nf q x =>
    simp only [Ent.word]
    cases e.inAt q
    exacts [.call (.cons (.at ..) .const), steady_nf ..]
  | _ => exact .at ..

theorem steady_release (e : Ent ℕ) (y L) : Steady ω fun ω => release (U := U) P (Ho ω) e y L := by
  have w (k : ℕ → Logged.Key) (l : List ℕ) : Steady ω fun ω => l.map fun i => e.word (Ho ω) y.r y.f (k i) := .map (fun _ => steady_word ..) l
  filter_upwards [Steady.all (fun x : In ℕ × ℕ × ℕ => steady_nf e.sk x.1 x.2.1) (e.ins ×ˢ filed P L), steady_word e y.r y.f .chg, w .B _, w .out _, w .rk _,
    w .fr _, Steady.map (fun q => w (.nf q) (span P y.r)) (List.range e.N), Steady.map (fun k => steady_out e ((perm e.co).idxOf k)) (List.range e.outs.length),
    steady_pk e.sk 0, steady_change e y.f] with ω' a b c d f g i j k l
  simp only [release, Logged.made, bun]
  rw [b, c, d, f, g, i, j, k, l]
  exact if_congr (and_congr_right' (and_congr_right' (forall₂_congr fun x hx => and_congr_right' (forall₂_congr fun z hz => by
    rw [a (x, z) (List.mem_product.2 ⟨hx, hz⟩)])))) rfl rfl

theorem steady_idx (w : Wal U) (a) : Steady ω (w.idx · a) :=
  (Steady.then (fun sk ω => (List.range (w.n + 1)).map (pk (Ho ω) sk)) (.at ..) fun sk => .map (steady_pk sk) _).comp (·.idxOf a)

/-- The algorithms of the model of the logged design read finitely many points. -/
theorem logged_finitary (ω) : Finitary (Logged.scheme (U := U) P) ω where
  new _ _ := .const
  addr _ _ ws _ := by
    cases ws with
    | nil => exact .of_forall fun _ => rfl
    | cons w _ => exact .pair ((Steady.then (fun sk ω => pk (Ho ω) sk (w.1.n + 1)) (.at ..) fun _ => steady_pk ..).comp some) .const
  wake _ _ _ _ := .const
  pay y p t L ws B := by
    cases ws with
    | nil => exact .const
    | cons w ws =>
      let N := P.size p.ins.length p.outs.length
      let g : ℤ := ((p.ins.map (·.2.v)).sum : ℕ) - ((p.outs.map (·.2)).sum : ℕ) - p.v
      let e (ω : K Tag ℕ → ℕ) : Ent ℕ := ⟨ω (.atom (2 * w.1.a)), ω (.atom (2 * t + 1)), p.ins.map fun x => ⟨w.1.idx ω x.1, x.2.rcm, (x.2.tri (Ho ω)).cm (Ho ω)⟩,
        p.outs, N, g.toNat, P.cap N p.info p.memo g.toNat, P.lmax y.r, p.v, p.info, p.memo,
        (List.range N).map (Logged.coin (Ho ω) (ω (.atom (2 * t + 1))) 0), (List.range (N - 1)).map (Logged.coin (Ho ω) (ω (.atom (2 * t + 1))) 1)⟩
      have c (r l) : Steady ω fun ω => List.map (Logged.coin (Ho ω) (ω (.atom (2 * t + 1))) r) l :=
        .then (fun z ω => l.map (Logged.coin (Ho ω) z r)) (.at ..) fun z => .map (steady_coin z r) l
      have he : Steady ω e := by
        filter_upwards [Steady.at ω (.atom (2 * w.1.a)), Steady.at ω (.atom (2 * t + 1)), c 0 (.range N), c 1 (.range (N - 1)),
          Steady.map (fun x : ℕ × Note ℕ => ((steady_idx w.1 x.1).pair (steady_cm x.2)).comp fun u => (⟨u.1, x.2.rcm, u.2⟩ : In ℕ)) p.ins] with ω' a b c d f
        simp only [e]; rw [c, d, f, a, b]
      filter_upwards [he, steady_release (U := U) (P := P) (e ω) y L] with ω' a b
      change (if _ then (release P (Ho ω') (e ω') y L, [{ w.1 with plans := (y.u, e ω') :: w.1.plans }], B) else _) =
        if _ then (release P (Ho ω) (e ω) y L, [{ w.1 with plans := (y.u, e ω) :: w.1.plans }], B) else _
      rw [a, b]
  redo y _ L ws _ := by
    refine .pair ?_ .const
    cases ws.head?.bind (·.1.plans.lookup y.u)
    exacts [.const, steady_release ..]
  take x _ L ws _ := by
    refine .pair ?_ .const
    cases ws.head? with
    | none => exact .const
    | some w =>
      filter_upwards [steady_idx w.1 x.1, steady_cm x.2, Steady.all (fun y : ℕ × Note ℕ => steady_cm y.2) w.2] with ω' a b c
      simp only [Option.bind_some, a, b]
      exact if_congr (by simp +contextual only [c]) rfl rfl
  ask _ _ _ _ _ _ _ := .const
  hear _ _ _ _ _ _ := .const
  serve _ _ _ _ _ := .const
  build _ _ _ _ _ _ := .const
  valid _ _ _ := .const
  has _ _ _ _ := .const
  call c _ B := by
    cases c with
    | ask c => exact .pair (.pair (.at ..) .const) .const
    | free Y g D => exact (Steady.map (fun c : Call => .at ω (.call c.1 c.2)) D).comp fun l =>
        ((0, if Y.group g ⊆ l then (Y, g) ::ₘ B else B), if Y.group g ⊆ l then (Y, g) ::ₘ B else B)

/-- Programs that compute the plays exist for every attacker. -/
theorem logged_plays {N : ℕ} [NeZero N] (E vmax X) (A : Adv (sig U)) : ∃ d, Plays (N := N) E vmax (Logged.scheme P) X A d :=
  Finitary.plays logged_finitary ..
end logged

end Games.N000012.Privacy
