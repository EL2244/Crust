import Proofs.LiveActions
/-! Bundles, approvals and stamps are built. -/
set_option maxHeartbeats 2000000
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {ob : Nat → Option (Obj Hi)}
def Nm (c : Cfg) (E : Env) (C : Ev → Prop) (k : Kind) (l : List W) (A : W) : Prop := Ok E C (nm c k l) A ∧ 0 ∉ l ∧ l.length ≤ c.room
theorem nm_mk (hc : c.Ok) {k : Kind} {o : List W} (h0 : 0 ∉ o) (h1 : o.length ≤ c.room) : Tot E C (nm c k o) (Nm c E C k o) (2 ^ 19) :=
  (nm_tot hc h1).mono (fun _ h _ => ⟨h, h0, h1⟩) (by have := hc.2.2.1; omega)
theorem sets_ {f : Sets → Pg β} {R : β → Prop} {n : Nat} (hc : c.Ok) {k : Kind} {l r o : List W} (h0 : 0 ∉ o) (h1 : o.length ≤ c.room)
    (h2 : ∀ A, Nm c E C k o A → Tot E C (f ⟨0, fill c l, fill c r, fill c o, A⟩) R (n - 2 ^ 19)) (hn : 2 ^ 19 ≤ n := by omega) : Tot E C (sets c k l r o >>= f) R n := by
  simp only [sets, bind_assoc, pure_bind]; exact (nm_mk hc h0 h1).then (fun A _ => h2 A) hn
theorem same_nm (G : Fine E C) (hc : c.Ok) {ctx : W} {k : Kind} (L R : List (W × List W)) (ws : List W) (h1 : ∀ x ∈ L ++ R, Nm c E C k x.2 x.1) (h0 : 0 ∉ ws)
    (h2 : (L.flatMap (·.2) ++ ws).Perm (R.flatMap (·.2))) (h3 : (R.flatMap (·.2)).length ≤ 2 * c.room) :
    Tot E C (same c ctx (L.map (fun x => lst k x.1 (fill c x.2)) ++ ws.map .word) (R.map fun x => lst k x.1 (fill c x.2))) (fun _ => True)
      ((L.length + ws.length + R.length) * 2 ^ 19 + 3) := by
  have e : ∀ M : List (W × List W), (∀ x ∈ M, 0 ∉ x.2) → (M.map fun x => lst k x.1 (fill c x.2)).flatMap (·.mem) = M.flatMap (·.2) := fun M => by
    induction M with
    | nil => intro; rfl
    | cons a M ih => intro h; simp only [List.map_cons, List.flatMap_cons, lst_mem (h a List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
  have e' : (ws.map Part.word).flatMap (·.mem) = ws := by
    clear h2
    induction ws with
    | nil => rfl
    | cons a M ih =>
      rw [List.map_cons, List.flatMap_cons, ih fun h => h0 (List.mem_cons_of_mem _ h), Part.mem, nz_self (by simpa using fun e => h0 (by simp [← e]))]; rfl
  have e1 := e L fun x hx => (h1 x (List.mem_append_left _ hx)).2.1
  have e2 := e R fun x hx => (h1 x (List.mem_append_right _ hx)).2.1
  refine (same_tot G (k := 2 ^ 19) (fun n o hm => ?_) (by rw [List.flatMap_append, e1, e2, e']; exact h2)
    (by rw [List.flatMap_append, e1, e', h2.length_eq]; exact h3)).le (by simp only [List.length_append, List.length_map]; omega)
  have : ∃ x ∈ L ++ R, lst k x.1 (fill c x.2) = .set n o := by
    simp only [List.mem_append, List.mem_map] at hm ⊢
    rcases hm with (⟨x, a, b⟩ | ⟨_, _, b⟩) | ⟨x, a, b⟩
    · exact ⟨x, .inl a, b⟩
    · cases b
    · exact ⟨x, .inr a, b⟩
  obtain ⟨x, hx, e⟩ := this
  cases e
  have := hc.2.2.1; have := (h1 x hx).2.2
  exact ⟨(h1 x hx).1, (nm_cost hc).le⟩
variable {o : Order} {m : W} {R : W → Nat → W} {K : HHost Hi} {B : List Blk} {s : Hi.St} {bd : Nat → W} {Pos : W → Nat → Prop} {k : Nat}
structure PolF (E : Env) (C : Ev → Prop) (a : Acct) (z : Pol) (ls : List Ln) : Prop where
  wf : a.alg < 256 ∧ 1 ≤ a.t ∧ a.t ≤ 16 ∧ a.ks.length ≤ 16
  ls' : All2 (fun k x => Ok E C (leaf k) x) a.ks z.ls
  kr : Ok E C (tree .kn (fun l => pure (l.headD 0)) 1 4 z.ls) z.kr
  avk : Hs E C .pol [num a.alg, num a.t, z.kr, z.hv] z.avk
  c0 : Hs E C .c0 [] z.c0
  cl : Ok E C (links z.c0 (ls.map fun l => (l.fee, l.w))) z.cl
theorem links_cost : ∀ {l : List Link} {s : W}, Cost E (links s l) l.length
  | [], _ => .pure
  | _ :: l, _ => (Cost.h.bind fun _ _ => links_cost (l := l)).le (by simp; omega)
theorem all2_map {γ : Type} {R : α → β → Prop} {f : γ → α} {g : γ → β} : ∀ {l : List γ}, (∀ x ∈ l, R (f x) (g x)) → All2 R (l.map f) (l.map g)
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self) (all2_map fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem All2.get {R : α → β → Prop} : ∀ {l : List α} {m : List β}, All2 R l m → ∀ (i : Nat) a, l[i]? = some a → ∃ b, m[i]? = some b ∧ R a b
  | _, _, .cons h _, 0, _, e => by cases e; exact ⟨_, rfl, h⟩
  | _, _, .cons _ h, i + 1, a, e => h.get i a e
variable (G : Fine E C) (hc : c.Ok)
include G hc
theorem auths_mk {a : Acct} {z : Pol} {ls : List Ln} {e : Nat} {M : W} (hz : PolF E C a z ls) (hl : ∀ l ∈ ls, LnF c E C o z.m e l) (ha : ∀ l ∈ ls, l.avk = z.avk)
    (h0 : ls ≠ []) (hr : ls.length ≤ c.room)
    (hM : Hs E C .msg [z.m, z.cl, z.avk] M) : ∀ (sg : List (Nat × Str)) (b : Bld Hi) (next n : Nat), next ≤ 16 → sg.length ≤ a.t → (sg.map (·.1)).Pairwise (· < ·) →
    (∀ k ∈ sg, next ≤ k.1 ∧ ∃ y, a.ks[k.1]? = some y ∧ E.vf a.alg y.1 M k.2) →
    Mk c E C ob b (fun x => (x = none ∧ next = 0 ∧ sg.length = a.t) ∨
      ∃ t u A, x = some (.auths t u A) ∧ Hs E C .on [z.avk, z.m] u ∧ Hs E C .sg [z.avk, z.m, z.cl, num next, num sg.length] t ∧ Nm c E C .act [] A) n →
    Mk c E C ob (auths c a z ls b next sg.length sg) (fun x => ∃ u A, x = some (.auths 0 u A) ∧ Hs E C .on [z.avk, z.m] u ∧ Nm c E C .act (ls.map (·.ar)) A)
      (n + sg.length * 40 + (ls.length + 2) * 2 ^ 20) := fun sg => by
  induction sg with
  | nil =>
    intro b next n hx _ _ _ hb
    have sm : num next >>> 64 = 0 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ushiftRight, num, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; show _ = 0; omega)
    clear hx
    have z0 : 0 ∉ ls.map (·.ar) := fun h => let ⟨l, a, b⟩ := List.mem_map.mp h; G.ne0 (ok_h.mp (hl l a).ar) b
    simp only [auths]
    refine (hb.node .nil (k := (ls.length + 2) * 2 ^ 20) (R := fun x => ∃ u A, x = .auths 0 u A ∧ Hs E C .on [z.avk, z.m] u ∧ Nm c E C .act (ls.map (·.ar)) A) fun _ _ hx hy => ?_).mono
      fun _ ⟨_, a, _, _, b, d⟩ => ⟨_, _, b ▸ a, d⟩
    subst hy
    obtain ⟨_, _, h⟩ | ⟨t, u, A, rfl, hu, ht, hA⟩ := hx
    · have := hz.wf; simp at h; omega
    simp only [bind_assoc, pure_bind]
    refine sets_ hc z0 (by simpa using hr) fun A' hA' => ?_
    simp only [step, walk, opens, Sets.add, bind_assoc]
    refine Ok.k_ (a := ls.map fun l => (l.fee, l.w)) (n := ls.length * 2) (ok_mapM.mpr (all2_map fun l h => by simpa using ⟨_, ha l h ▸ (hl l h).au, (hl l h).w⟩))
      ((Cost.mapM (n := 2) fun _ _ => Nat.le_refl _).le (by simp)) <| hz.cl.k_ (n := ls.length) (links_cost.le (by simp)) <| ht.k_ <|
      Tot.need_ ⟨by simpa using h0, sm, rfl⟩ <| Ok.k_ (a := ls.map (·.ar)) (n := ls.length) (ok_mapM.mpr (all2_map fun l h => (hl l h).ar))
      ((Cost.mapM (n := 1) fun _ _ => Nat.le_refl _).le (by simp)) <| hz.c0.k_ ?_
    simp only [ite_true, pure_bind]
    exact (same_nm G hc [(A, [])] [(A', _)] _ (by simpa using ⟨hA, hA'⟩) z0 (by simp) (by simp; omega)).then
      (fun _ _ _ => .pure ⟨_, _, rfl, hu, hA'⟩) (by simp; omega)
  | cons y sg ih =>
    intro b next n _ h1 h2 h3 hb
    obtain ⟨a1, key, a2, a3⟩ := h3 y List.mem_cons_self
    obtain ⟨x, b1, b2⟩ := hz.ls'.get _ _ a2
    have wf := hz.wf
    have lt := (List.getElem?_eq_some_iff.mp a2).1
    obtain ⟨sb, x', c1, c2, c3, c4⟩ := sibs_ok (i := y.1) (by rw [← hz.ls'.len]; omega) hz.kr
    obtain rfl : x = x' := by
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp b1
      rw [Nat.mod_eq_of_lt (by omega), Nat.one_mul, List.drop_eq_getElem_cons h] at c3; exact ok_pure.mp c3
    simp only [List.map_cons, List.pairwise_cons, List.length_cons] at h1 h2
    simp only [auths, List.length_cons, Nat.add_sub_cancel]
    have run : Tot E C (Sign.run ⟨a.alg, a.t, z.kr, z.hv, z.m, z.cl, next, sg.length + 1, key, y.1, sb, y.2⟩) (fun r =>
        Hs E C .sg [z.avk, z.m, z.cl, num next, num (sg.length + 1)] r.1 ∧ Hs E C .sg [z.avk, z.m, z.cl, num (y.1 + 1), num sg.length] r.2.1 ∧
        Hs E C .on [z.avk, z.m] r.2.2) 12 := by
      simp only [Sign.run, Sign.test, bind_assoc, pure_bind]
      exact hz.avk.k_ <| Tot.need_ (by omega) <| b2.k_ (n := 1) Cost.h <|
        c4.k_ (n := 4) (c2 ▸ path_cost) <| Tot.need_ rfl <| hM.k_ <| Ok.k_ (a := ()) (n := 1) (ok_sig.mpr ⟨a3, G.sg .., ok_pure.mpr rfl⟩)
          (by simp [Cost, Pg.log, a3, pure]) <| Tot.h_ fun _ u0 => Tot.h_ fun _ u1 => Tot.h_ fun _ u2 => .pure ⟨u0, u1, u2⟩
    refine (ih _ (y.1 + 1) (n + 0 + 40) (by omega) (by omega) h2.2 (fun k hk => ⟨h2.1 _ (List.mem_map_of_mem hk), (h3 k (List.mem_cons_of_mem _ hk)).2⟩)
      ((hb.node .nil (k := 40) (R := fun x => ∃ t u A, x = .auths t u A ∧ Hs E C .on [z.avk, z.m] u ∧ Hs E C .sg [z.avk, z.m, z.cl, num (y.1 + 1), num sg.length] t ∧ Nm c E C .act [] A)
        fun _ _ hx hy => ?_).mono fun _ ⟨_, a, t, u, A, b, d⟩ => .inr ⟨t, u, A, b ▸ a, d⟩)).mono fun _ h => h
    subst hy
    simp only [bind_assoc, pure_bind]
    refine Tot.get_ a2 <| c1.k_ (n := 16) (sibs_cost (k := 0) fun _ => .pure) ?_
    obtain ⟨rfl, h⟩ | ⟨t, u, A, rfl, hu, ht, hA⟩ := hx <;> simp only [step]
    · exact run.then fun r _ q => Tot.need_ h <| (name_nil hc).then fun A _ hA => .pure ⟨_, _, A, rfl, q.2.2, q.2.1, hA, by simp, Nat.zero_le _⟩
    · exact run.then fun r _ q => Tot.need_ (ht.fn q.1) <| .pure ⟨_, _, A, rfl, hu, q.2.1, hA⟩
variable (L : HLaws c K E C B s bd Pos) (hn : K.now s < c.emax)
include L hn
theorem actions_mk : ∀ (r : List Ln) (l : Ln), (l :: r).length ≤ c.room →
    (∀ x ∈ l :: r, LnF c E C o m (K.now s) x ∧ x.it.role ≠ .fee ∧ (x.it.role = .spend → Aged c E C Hi.room B R (K.now s) k x)) →
    Mk c E C ob (actions c K B s R l r) (fun z => ∃ A, z = some (.act (K.tip s (K.now s)) (.ofInt 72 ((l :: r).map (·.sv)).sum) A) ∧
      Nm c E C .act ((l :: r).map (·.d)) A) ((r.length + 1) * ((k + 2) * (8 * unit c B) + 2 ^ 22)) := fun r l h1 h2 => by
  obtain ⟨a1, a2, a3⟩ := h2 l List.mem_cons_self
  have z0 : 0 ∉ (l :: r).map (·.d) := fun h => let ⟨x, a, b⟩ := List.mem_map.mp h; G.ne0 (ok_h.mp ((h2 x a).1.d (h2 x a).2.1)) b
  have z1 : 0 ∉ [l.d] := fun h => z0 (by simp at h; simp [← h])
  have b := action_mk (ob := ob) G hc L hn a1 a2 a3
  cases r with
  | nil => exact b.mono (fun _ ⟨A, e, h⟩ => ⟨A, by simpa using e, h, z1, room_pos hc⟩) (by simp)
  | cons l' r =>
    simp only [actions]
    refine (b.node (actions_mk r l' (by simp at h1 ⊢; omega) fun x hx => h2 x (List.mem_cons_of_mem _ hx)) (k := 2 ^ 22)
      (R := fun z => ∃ A, z = .act (K.tip s (K.now s)) (.ofInt 72 ((l :: l' :: r).map (·.sv)).sum) A ∧ Nm c E C .act ((l :: l' :: r).map (·.d)) A)
      fun _ _ hx hy => ?_).mono (fun _ ⟨_, a, _, b, d⟩ => ⟨_, b ▸ a, d⟩) (by rw [List.length_cons, Nat.succ_mul (r.length + 1)]; omega)
    obtain ⟨A, rfl, hA⟩ := hx
    obtain ⟨A', rfl, hA'⟩ := hy
    simp only [bind_assoc, pure_bind]
    refine sets_ hc z0 (by simpa using h1) fun A2 h3 => ?_
    simp only [step]
    exact Tot.need_ trivial <| (same_nm G hc [(A, [l.d]), (A', _)] [(A2, _)] [] (by simpa using ⟨⟨hA, z1, room_pos hc⟩, hA', h3⟩) (by simp) (by simp)
      (by simp at h1 ⊢; omega)).then (fun _ _ _ => .pure ⟨A2, by rw [← BitVec.ofInt_add]; rfl, h3⟩) (by simp)
theorem bundle_mk {f : Ln} {as : List Ln} (h1 : as.length + 1 ≤ c.room) (hf : LnF c E C o m (K.now s) f) (hf' : f.it.role = .fee) (em : K.now s ≤ f.it.em)
    (h2 : ∀ x ∈ as, LnF c E C o m (K.now s) x ∧ x.it.role ≠ .fee ∧ (x.it.role = .spend → Aged c E C Hi.room B R (K.now s) k x))
    (h3 : o.fee ≤ f.it.fm ∧ o.x.vb.natAbs ≤ MAX ∧ (as.map (·.sv)).sum = o.x.vb + f.it.o.v ∧ (as = [] → o.x.vb = 0)) :
    Mk c E C ob (bundle c K B s R o f as) (fun z => ∃ A, z = some (.bun (K.tip s (K.now s)) 0 A) ∧ Nm c E C .act (as.map (·.d) ++ [f.d]) A)
      ((as.length + 1) * ((k + 2) * (8 * unit c B) + 2 ^ 22)) := by
  obtain ⟨p1, ⟨nn, p0, p2⟩, p3⟩ := hf.fe hf'
  have d0 := G.ne0 (ok_h.mp p3)
  have z1 : 0 ∉ [f.d] := by simpa using d0.symm
  have cc : ∀ {n : Note} {u}, Cost E (n.fcw f.au f.it.em u) 3 := Cost.need.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .h
  cases as with
  | nil =>
    have vb := h3.2.2.2 rfl
    have v0 : f.it.o.v = 0 := by have := h3.2.2.1; simp at this; omega
    have m0 : f.it.fm = 0 := by obtain ⟨_, k, _⟩ := ok_bind.mp p1; have : f.it.fm ≤ f.it.o.v := (ok_need.mp k).2; omega
    have f0 : o.fee = 0 := by omega
    simp only [bundle]
    refine (Mk.nil.fix .nil (k := 12) (R := fun z => ∃ A, z = .bun (K.tip s (K.now s)) 0 A ∧ Nm c E C .act [f.d] A) fun _ _ hx hy => ?_).mono
      (fun _ ⟨_, a, _, b, d⟩ => ⟨_, b ▸ a, d⟩) (by simp)
    subst hx hy; simp only [step, dFee, bind_assoc]
    rw [f0, vb] at p3
    have p0 : Ok E C (Note.change ⟨f.it.o.pk, 0, f.t, f.it.o.rcm⟩ 0 (K.now s)) nn := by rw [f0] at p0; simpa only [Note.change, Note.at, v0] using p0
    have p1 : Ok E C (Note.fcw ⟨f.it.o.pk, 0, f.t, f.it.o.rcm⟩ f.au f.it.em 0) f.w := by rw [m0] at p1; simpa only [Note.fcw, Note.at, v0] using p1
    exact p0.k_ (n := 1) (Nat.le_refl _) <| p2.k_ .h <| Tot.need_ ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, rfl, G.ne0 (ok_h.mp p2), Nat.le_of_lt hn, em⟩ <|
      p1.k_ cc <| p3.k_ .h <| (name_one hc d0).then fun A _ hA => .pure ⟨A, rfl, hA, z1, room_pos hc⟩
  | cons l r =>
    simp only [bundle]
    refine ((actions_mk G hc L hn r l (by omega) h2).node .nil (k := 2 ^ 22)
      (R := fun z => ∃ A, z = .bun (K.tip s (K.now s)) 0 A ∧ Nm c E C .act ((l :: r).map (·.d) ++ [f.d]) A)
      fun _ _ hx hy => ?_).mono (fun _ ⟨_, a, _, b, d⟩ => ⟨_, b ▸ a, d⟩) (by rw [List.length_cons, Nat.succ_mul (r.length + 1)]; omega)
    obtain ⟨A, rfl, hA⟩ := hx
    subst hy
    simp only [bind_assoc, pure_bind]
    refine sets_ hc (fun h => (List.mem_append.mp h).elim hA.2.1 z1) (by simpa using h1) fun A2 h4 => ?_
    simp only [step, dFee, Sets.add, bind_assoc]
    exact p0.k_ (n := 1) (Nat.le_refl _) <| p2.k_ .h <| Tot.need_ ⟨h3.1, hf.v, h3.2.1, by rw [h3.2.2.1]; rfl, G.ne0 (ok_h.mp p2), Nat.le_of_lt hn, em⟩ <|
      p1.k_ cc <| p3.k_ .h <|
      (same_nm G hc [(A, _)] [(A2, _)] [f.d] (by simpa using ⟨hA, h4⟩) z1 (by simp) (by simp at h1 ⊢; omega)).then (fun _ _ _ => .pure ⟨A2, rfl, h4⟩) (by simp)
end PrimeDesign
