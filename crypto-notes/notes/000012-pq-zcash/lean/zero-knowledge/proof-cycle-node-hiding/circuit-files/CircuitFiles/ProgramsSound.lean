import CircuitFiles.Programs
/-! If the terms of a source vanish, so do the registers of Q that the check names. -/
namespace StepInputs
open CompiledCircuits TowerField Leaf RecursiveGate
variable (ρ : Env) (Q : Array Op)
def vals (r : ℕ) : List K := (terms Q)[r]!.ev ρ
def val (r : ℕ) : K := (vals ρ Q r).getD 0 0
variable {ρ Q} {A : Cv} {a : Sim}
theorem fold_keep : ∀ (l : List Op) (R : Array Tm), (l.foldl push R).size = R.size + l.length ∧ ∀ r < R.size, (l.foldl push R)[r]! = R[r]!
  | [], _ => ⟨rfl, fun _ _ => rfl⟩
  | o :: l, R => by
    have s : (push R o).size = R.size + 1 := by cases o <;> simp [push]
    have := fold_keep l (push R o)
    refine ⟨by rw [List.foldl_cons, this.1, s, List.length_cons]; omega, fun r h => ?_⟩
    rw [List.foldl_cons, this.2 r (by omega)]
    cases o <;> simp [push, Array.getElem_push_lt, h, Nat.lt_succ_of_lt h]
theorem vals_app {X r} (h : r < Q.size) : vals ρ (Q ++ X) r = vals ρ Q r := by
  have := (fold_keep Q.toList #[]).1
  rw [vals, vals, terms, terms, Array.foldl_append, ← Array.foldl_toList (xs := X), (fold_keep _ _).2 r (by rw [← Array.foldl_toList, this]; simpa)]
theorem terms_at (w : ordered Q = true) {r : ℕ} {o : Op} (e : Q[r]? = some o) : (terms Q)[r]! = (push (terms Q) o).back! := by
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp e
  have b := List.all_eq_true.mp w r (List.mem_range.mpr h)
  rw [getElem!_pos Q r h] at b
  have s : terms Q = (Q.toList.drop (r + 1)).foldl push (push ((Q.toList.take r).foldl push #[]) Q[r]) := by
    rw [terms, ← Array.foldl_toList]
    conv_lhs => rw [← List.take_append_drop r Q.toList, List.drop_eq_getElem_cons (by simpa)]
    rw [List.foldl_append]; rfl
  have n : ((Q.toList.take r).foldl push #[]).size = r := by rw [(fold_keep _ _).1]; simp; omega
  generalize (Q.toList.take r).foldl push #[] = R at s n
  have k : ∀ x ≤ r, (terms Q)[x]! = (push R Q[r])[x]! := fun x l => by
    rw [s, (fold_keep _ _).2 x (by cases Q[r] <;> simp [push] <;> omega)]
  have k' : ∀ x < r, (terms Q)[x]! = R[x]! := fun x l => (k x l.le).trans ((fold_keep [Q[r]] R).2 x (by omega))
  rw [k r le_rfl]
  generalize Q[r] = o at b
  cases o <;> simp only [args, List.all_eq_true, decide_eq_true_eq, List.mem_singleton, forall_eq] at b
  · simp only [push, ← n, Array.back!_push]; rw [List.map_congr_left fun x m => k' x (b x m)]; simp
  · simp only [push, ← n, Array.back!_push]; rw [k' _ b]; simp
theorem vals_op (w : ordered Q = true) {r o l} (e : Q[r]? = some (.app o l)) : vals ρ Q r = sem ρ o (l.map (val ρ Q)) := by
  rw [vals, terms_at w e, push, Array.back!_push, ev_ap, List.map_map]; rfl
theorem val_out (w : ordered Q = true) {r j x} (e : Q[r]? = some (.out j x)) : val ρ Q r = (vals ρ Q x).getD j 0 := by
  rw [val, vals, terms_at w e, push, Array.back!_push]; rfl
theorem closed_sem {ρ' : Env} {o} (h : closed o = true) (c : hashes o = true → ρ.c = ρ'.c) (x) : sem ρ o x = sem ρ' o x := by
  cases o <;> first | rfl | simp only [sem, c rfl] | cases h
theorem consts {kv} (hc : ρ.c = realC) (hk : ∀ i x, kv i = some x → ρ.v i = x) (r x) (e : known (Q.foldl (cpush kv) #[]) r = some x) : val ρ Q r = x := by
  have : ∀ (l : List Op) (R : Array Tm) (A : Cv), A.size = R.size → (∀ r y, A.getD r none = some y → R[r]!.ev ρ = y) →
      ∀ r y, (l.foldl (cpush kv) A).getD r none = some y → (l.foldl push R)[r]!.ev ρ = y := fun l => by
    induction l with
    | nil => exact fun _ _ _ h => h
    | cons o l ih =>
      intro R A s h
      have key : ∀ t x, (∀ y, x = some y → Tm.ev ρ t = y) → ∀ r y, (A.push x).getD r none = some y → (R.push t)[r]!.ev ρ = y := fun t x q r y e => by
        rcases lt_trichotomy r R.size with l | rfl | l
        · have := h r y; simp [Array.getElem_push_lt, l, s, Nat.lt_succ_of_lt l] at e this ⊢; exact this e
        · rw [← s] at e; simp at e ⊢; exact q y e
        · simp [s, show ¬ r < R.size + 1 by omega] at e
      refine ih _ _ (by cases o <;> simp [cpush, push, s]) ?_
      rcases o with ⟨o, l⟩ | ⟨j, u⟩
      · refine key _ _ fun y e => ?_
        rw [ev_ap]
        revert e; split <;> intro e
        · obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.mp e; rw [← hk _ _ e']; rfl
        split_ifs at e with c
        obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.mp e
        clear e; rename' e' => e
        rw [closed_sem (ρ' := ⟨0, cF, fun _ _ => []⟩) c fun _ => hc.trans cF_eq.symm, List.map_map]
        congr 1
        induction l generalizing z with
        | nil => cases e; rfl
        | cons u l ih =>
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
          obtain ⟨b, e1, c, e2, rfl⟩ := e
          obtain ⟨d, e3, rfl⟩ := Option.map_eq_some_iff.mp e1
          rw [List.map_cons, ih c e2, ← h u d e3]; rfl
      · refine key _ _ fun y e => ?_
        obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.mp e
        rw [← h u z e']; rfl
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.mp e
  rw [← Array.foldl_toList] at e'
  rw [val, vals, terms, ← Array.foldl_toList, this _ #[] #[] rfl (by simp) r y e']

def Cn.v (V : ℕ → K) (u : Cn) : Cu := (u.t, lfK u.n u.f, mapD V u.k, mapD V u.p, mapD V u.q)
section top
variable {V : ℕ → K} {lo' : Cn → Option (D ℕ)} {z : ℕ} {k : D ℕ} {m : List ℕ} {c : Cf} (z0 : V z = 0) (h : ∀ u d, lo' u = some d → mapD V d = lo c (u.v V))
include z0
theorem four_v (o) : mapD V (four z m o) = dg (m.map V) o := by
  have : ∀ i, V (m.getD i z) = (m.map V).getD i 0 := fun i => by rw [← z0, List.getD_map]
  simp only [mapD, four, dg, this]
include h
theorem chnN_v (b) : ∀ j u, chnN lo' z k m b j = some u → u.v V = (chn c (mapD V k) (m.map V) b j).1
  | 0, _, e => by cases e; simp only [Cn.v, bkN, chn, bk, four_v z0, List.length_map]
  | j + 1, _, e => by
    simp only [chnN, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
    obtain ⟨d, ⟨u, e1, e2⟩, rfl⟩ := e
    simp only [Cn.v, bkN, chn, bk, four_v z0, List.length_map, h _ _ e2, ← chnN_v b j u e1]
theorem trN_v : ∀ n b l f u, trN lo' z k m n b l f = some u → u.v V = (tr c (mapD V k) (m.map V) n b l f).1
  | 0, _, _, _, _, e => by rw [tr, List.length_map]; exact chnN_v z0 h _ _ _ e
  | n + 1, b, l, f, u, e => by
    rw [tr]; rw [trN] at e; split_ifs at e ⊢; · exact trN_v n _ _ _ _ e
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
    obtain ⟨p, ⟨x, e1, e2⟩, q, ⟨y, e3, e4⟩, rfl⟩ := e
    simp only [Cn.v, h _ _ e2, h _ _ e4, ← trN_v n _ _ _ _ e1, ← trN_v n _ _ _ _ e3]
end top

section
variable (w : ordered Q = true) (hA : ∀ r x, known A r = some x → val ρ Q r = x)
include hA
theorem eqv_v {x y} (h : eqv A x y = true) : val ρ Q x = val ρ Q y := by
  simp only [eqv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  rcases h with rfl | ⟨⟨c, e⟩, h⟩; · rfl
  rw [hA _ _ e, hA _ _ (h ▸ e)]
theorem eqs_v : ∀ {l m}, eqs A l m = true → l.map (val ρ Q) = m.map (val ρ Q)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => have h := Bool.and_eq_true_iff.mp h; congrArg₂ List.cons (eqv_v hA h.1) (eqs_v h.2)
include w
theorem chooses_v {b x y r} (h : chooses Q A b x y r = true) : val ρ Q r = if val ρ Q b = 1 then val ρ Q y else val ρ Q x := by
  unfold chooses at h; split at h; swap; · cases h
  next u g e1 =>
  rw [Bool.and_eq_true_iff] at h; obtain ⟨a1, h⟩ := h; split at h; swap; · cases h
  next i c e2 =>
  rw [Bool.and_eq_true_iff] at h; obtain ⟨a2, h⟩ := h; split at h; swap; · cases h
  next l e3 =>
  have v3 : val ρ Q i = val ρ Q x ^^^ val ρ Q y := by rw [val, vals_op w e3, eqs_v hA h]; simp [sem]
  have v2 : val ρ Q g = if val ρ Q b = 1 then val ρ Q i else 0 := by rw [val, vals_op w e2, ← eqv_v hA a2]; rfl
  rw [val, vals_op w e1]
  simp only [sem, List.map, List.foldr, List.getD_cons_zero, v2, v3, eqv_v hA a1]
  split <;> simp [← BitVec.xor_assoc]
theorem isCall_v {c u} (h : isCall Q A c u = true) : let y := ρ.c u.t (lfK u.n u.f) (mapD (val ρ Q) u.k) (mapD (val ρ Q) u.p) (mapD (val ρ Q) u.q)
    ∀ j < width Q c, (vals ρ Q c).getD j 0 = (y.1.l ++ y.2.l).getD j 0 := by
  intro y j l
  unfold isCall at h; unfold width at l; split at h
  next n f hi t x e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, a⟩, b⟩ := h
    rw [vals_op w e, List.map_cons, eqs_v hA b, hA _ _ a]
    rw [e] at l
    cases hi; swap; · rfl
    replace l : j < 4 := l
    interval_cases j <;> rfl
  next e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨n, rfl⟩, a⟩, b⟩, ⟨⟨p0, p1⟩, p2⟩, p3⟩, ⟨⟨q0, q1⟩, q2⟩, q3⟩ := h
    have b := eqs_v hA b
    simp only [D.l, List.map, List.cons.injEq, and_true] at b
    rw [e] at l; replace l : j < 4 := l
    simp only [y, vals_op w e, sem, List.map, List.getD_cons_succ, List.getD_cons_zero, mapD, n, lfK, chooses_v w hA p0, chooses_v w hA p1,
      chooses_v w hA p2, chooses_v w hA p3, chooses_v w hA q0, chooses_v w hA q1, chooses_v w hA q2, chooses_v w hA q3, hA _ _ a, ← b.1, ← b.2.1, ← b.2.2.1, ← b.2.2.2]
    split <;> interval_cases j <;> rfl
  next => cases h
omit hA in
theorem isOut_v {j c r} (h : isOut Q j c r = true) : val ρ Q r = (vals ρ Q c).getD j 0 := by
  unfold isOut at h; split at h; swap; · cases h
  next e => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rw [val_out w e, h.1, h.2]
theorem isXof_v (z : known A a.z = some 0) {c l} (h : isXof Q A a c l = true) :
    ∀ j < width Q c, (vals ρ Q c).getD j 0 = (RootCheck.ora (xof ρ.c) (l.map (val ρ Q))).getD j 0 := by
  have z0 := hA _ _ z
  have wd : ∀ c, 4 ≤ width Q c := fun c => by unfold width; split <;> omega
  unfold isXof at h; dsimp only at h; split at h; swap; · cases h
  next t u e1 e2 =>
  have k := trN_v (c := ρ.c) z0 (fun u d e => by
    unfold low at e; dsimp only at e; split_ifs at e with q
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨⟨⟨q, o0⟩, o1⟩, o2⟩, o3⟩ := q
    have v := isCall_v w hA q
    have := wd (a.find u)
    cases e
    simp only [mapD, isOut_v w o0, isOut_v w o1, isOut_v w o2, isOut_v w o3, v 0 (by omega), v 1 (by omega), v 2 (by omega), v 3 (by omega)]
    rfl) _ _ _ _ _ e2
  intro j m
  rw [isCall_v w hA h j m, RootCheck.ora, xof, top, ← List.map_drop, ← List.map_take, List.length_map, ← four_v z0, ← k, ← z0, List.getD_map, hA _ _ e1]
  simp only [Cn.v, n64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
end

/-- ρ' gives the values of the source, ρ those of Q -/
theorem simulates_sound {c : Source} {p kv Z ex} (h : simulates Q a c p kv Z ex = true) {ρ' : Env} (hc : ρ.c = realC) (hk : ∀ i x, kv i = some x → ρ.v i = x)
    (real : c.real = true → ρ'.c = realC) (hx : ρ'.x 20 = RootCheck.ora (xof realC)) (pre : ∀ v r, c.pre v = some r → r < Q.size ∧ val ρ Q r = ρ'.v v)
    (off : ∀ v < 2 ^ 24, c.pre v = none → ρ.v (c.off + v) = ρ'.v v) (z : ∀ t ∈ c.s.zs, t.v ρ' = 0) :
    (∀ r ∈ Z, val ρ Q r = 0) ∧ ex.map (val ρ Q) = c.s.pub.map (·.v ρ') := by
  simp only [simulates, Bool.and_eq_true, same_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.mem_append, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e, w'⟩, w⟩, z0⟩, s⟩, h⟩, x⟩, b⟩, t⟩ := h
  have hA := consts (Q := Q ++ a.X) hc hk
  have cut : ∀ r < Q.size, val ρ (Q ++ a.X) r = val ρ Q r := fun r l => by rw [val, vals_app l, val]
  generalize (Q ++ a.X).foldl _ _ = A at *
  generalize Q ++ a.X = Q' at *
  rw [Stm.tm_inj e] at z ⊢
  replace z : ∀ r ∈ p.zs, val ρ' p.ops r = 0 := List.forall_mem_map.mp z
  have key : ∀ r < p.ops.size, val ρ' p.ops r = val ρ Q' (a.μ r) ∧
      (many p.ops[r]! = true → ∀ j < width Q' (a.μ r), (vals ρ' p.ops r).getD j 0 = (vals ρ Q' (a.μ r)).getD j 0) := fun r => by
    induction r using Nat.strong_induction_on with | _ r ih =>
    intro l
    have g := h r l
    have o := List.all_eq_true.mp (List.all_eq_true.mp w' r (List.mem_range.mpr l))
    have q : p.ops[r]? = some p.ops[r]! := by rw [getElem!_pos p.ops r l, Array.getElem?_eq_getElem l]
    have wd : 0 < width Q' (a.μ r) := by unfold width; split <;> omega
    have am : ∀ {o' y}, p.ops[r]! = .app o' y → y.map (val ρ' p.ops) = (y.map a.μ).map (val ρ Q') := fun {_ y} e => by
      rw [List.map_map]
      exact List.map_congr_left fun u m => by have := of_decide_eq_true (o u (e ▸ m)); exact (ih u this (by omega)).1
    unfold reads at g; dsimp only at g; split at g
    next v y e =>
      refine ⟨?_, by rw [e]; nofun⟩
      have v' : val ρ' p.ops r = ρ'.v v := by rw [val, vals_op w' (e ▸ q)]; rfl
      rcases Bool.or_eq_true_iff.mp g with g | g <;> split at g
      · next u _ f => rw [of_decide_eq_true g, cut _ (pre _ _ f).1, (pre _ _ f).2, v']
      · next f1 f2 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g
        rw [v', val, vals_op w f2, g.1, ← off v g.2 f1]; rfl
      · cases g
      · next u t f =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g
        obtain ⟨y, f1, f2⟩ := Option.bind_eq_some_iff.mp f
        have := z y (List.mem_toArray.mp (Array.mem_of_getElem? f1))
        rw [val, vals_op w' f2, g.1.1] at this
        rw [g.2, ← (ih t g.1.2 (by omega)).1]
        simpa [sem] using this
      · cases g
    next v y e =>
      split at g; swap; · cases g
      next f =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      exact ⟨by rw [val, val, vals_op w' (e ▸ q), vals_op w f, g.1.1, sem, sem, off v g.1.2 g.2], by rw [e]; nofun⟩
    next k y e => exact ⟨by rw [hA _ _ (of_decide_eq_true g), val, vals_op w' (e ▸ q)]; rfl, by rw [e]; nofun⟩
    next n y e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      have := fun j m => (isXof_v w hA z0 g.2 j m).symm
      rw [hc, ← hx, ← am e, ← g.1] at this
      rw [val, vals_op w' (e ▸ q)]
      exact ⟨this 0 wd, fun _ => this⟩
    next o' y _ _ _ _ e =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at g
      obtain ⟨⟨g1, g2⟩, g⟩ := g
      split at g; swap; · cases g
      next f =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      have : vals ρ' p.ops r = vals ρ Q' (a.μ r) := by
        rw [vals_op w' (e ▸ q), vals_op w f, g.1, eqs_v hA g.2, am e]
        exact closed_sem g1 (fun i => (real (g2.resolve_right (by simp [i]))).trans hc.symm) _
      exact ⟨by rw [val, this, val], fun _ _ _ => by rw [this]⟩
    next j u e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      have := of_decide_eq_true (o u (by rw [e]; exact .head _))
      exact ⟨by rw [val_out w' (e ▸ q), isOut_v w g.2, (ih u this (by omega)).2 g.1.1 j g.1.2], by rw [e]; nofun⟩
  refine ⟨fun r m => ?_, ?_⟩
  · rw [← cut r (b r (.inl m))]
    rcases t r m with t | t; · exact hA _ _ t
    obtain ⟨y, f, rfl⟩ := Option.map_eq_some_iff.mp t
    have := List.mem_toArray.mp (Array.mem_of_getElem? f)
    rw [← (key y (s y (.inl this))).1, z y this]
  · rw [List.map_congr_left fun r m => (cut r (b r (.inr m))).symm, ← x, List.map_map, List.map_map]
    exact List.map_congr_left fun r m => (key r (s r (.inr m))).1.symm
end StepInputs
