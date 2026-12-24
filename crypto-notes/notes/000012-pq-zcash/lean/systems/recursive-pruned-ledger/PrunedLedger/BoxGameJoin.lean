import PrunedLedger.StepGameBreak
/-! The box result joined to the game -/
namespace PrunedLedger
open Hide Classical M
variable {U N Q Z0 Z1 : Nat} {P : Rows} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat}
  {R : Rec U} {sh o : Sh} {B : Box} {pl} {σ : Hid (Hon U T) (Id U)} {n : T → T}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT S rs)
abbrev RL (P : Rows) (R : Rec U) (B : Box) : Prop :=
  Rels P (R.rels.map fun r => (r.1, r.2, 0)) (Hidden R) (B.v.map ({ · with an := 0 }))
theorem rels (I : Inv P ET ω R B pl σ) (X : Rd P S rs ω R sh o σ.s σ.π σ.h σ.D σ.ans n) : RL P R B := by
  let rs' := R.rels.map fun r => (r.1, r.2, 0)
  have mem : ∀ r ∈ rs', (r.1, r.2.1) ∈ R.rels := by
    intro r m; simp only [rs', List.mem_flatMap, List.mem_map] at m
    obtain ⟨_, m, rfl⟩ := m; exact m
  have A : ∀ r ∈ R.rels, ∀ e, σ.h.plans[r.1]? = some e → ∀ j < r.2.eff.c, (.A e j, r.2.eff.a j) ∈ σ.D := by
    intro r hr e m j hj
    obtain ⟨e', m', a, b, -⟩ := X.l.rel X.k hr; cases m.symm.trans m'
    exact (I.rel r hr e m (.A j) (by rwa [b.2.2.2.1, a] at hj)).mem (.inl (by simp [rid, Id.tag]))
  have Rl : Rels P rs' (fun v => ∃ x, (x, v) ∈ σ.D ∧ ¬ Opened n (tt x)) (B.v.map ({ · with an := 0 })) := by
    refine ⟨fun r m => (X.k.rel _ (mem r m)).choose_spec.2.2.1, fun r m r' m' j hj j' hj' e => ?_,
      fun r m r' m' e => ?_, fun r m j hj => ?_, List.forall_mem_map.2 fun x m => ?_⟩
    · obtain ⟨a, ha, -⟩ := X.l.rel X.k (mem r m); obtain ⟨a', ha', -⟩ := X.l.rel X.k (mem r' m')
      have := X.C.uniq (A _ (mem r m) a ha j hj) (e ▸ A _ (mem r' m') a' ha' j' hj')
      cases this; exact ⟨X.l.idx ha ha', rfl⟩
    · obtain ⟨a, ha, n1, b, -⟩ := X.l.rel X.k (mem r m); obtain ⟨a', ha', n2, b', -⟩ := X.l.rel X.k (mem r' m')
      obtain ⟨x, hx, -, -, c⟩ := X.k.rel _ (mem r m); obtain ⟨x', hx', -, -, c'⟩ := X.k.rel _ (mem r' m')
      simp only at *
      have ha2 := ha'; rw [← e] at ha2 hx'; cases ha.symm.trans ha2; cases hx.symm.trans hx'
      have lc : r.2.1.eff.c = r'.2.1.eff.c := by rw [b.2.2.2.1, b'.2.2.2.1, n1, n2]
      refine ⟨?_, fun g => ?_⟩
      · rw [c, c']; congr 1
        apply List.ext_getElem lc; intro j h1 h2
        simpa [Eff.a, List.getD, h1, h2] using X.C.val (A _ (mem r m) a ha j h1) (A _ (mem r' m') a ha' j h2)
      · apply List.ext_getElem (by rw [b.2.2.1, b'.2.2.1, n1, n2]); intro j h1 h2
        have w := fun t => (I.relw X (k := .tg j t) (mem r m) ha (by rwa [b.2.2.1, n1] at h1)).symm.trans
          (g ▸ I.relw X (k := .tg j t) (mem r' m') ha' (by rwa [b.2.2.1, n1] at h1))
        exact Prod.ext (by simpa [word, List.getD, h1, h2] using w false) (by simpa [word, List.getD, h1, h2] using w true)
    · obtain ⟨a, ha, -⟩ := X.l.rel X.k (mem r m)
      exact ⟨_, A _ (mem r m) a ha j hj, X.C.closed (by simp [Id.tag])⟩
    · refine (I.box x m).imp (fun ⟨r, hr, j, hj, e⟩ => ⟨(r.1, r.2, 0), ?_, j, hj, congrArg ({ · with an := 0 }) e⟩)
        fun g w hw ⟨_, a, b⟩ => X.C.not_ans a b (g w hw)
      exact List.mem_map.2 ⟨r, hr, rfl⟩
  refine ⟨Rl.n1, Rl.det, Rl.same, fun r m j hj => .inr ⟨_, mem r m, .inl (Eff.mem_A.2 ⟨j, hj, rfl⟩)⟩,
    fun x m => (Rl.box x m).imp_right fun g w a d => g w a ?_⟩
  rcases d with d | ⟨r, m, d | d⟩
  · obtain ⟨e, i, d⟩ := X.W.ots w d; exact ⟨_, d, X.C.closed Tag.noConfusion⟩
  · obtain ⟨j, hj, rfl⟩ := Eff.mem_A.1 d
    exact Rl.hd _ (List.mem_map_of_mem m) j hj
  obtain ⟨e, he, n1, b, -⟩ := X.l.rel X.k m
  have cm : ∀ i y u, Val P ET ω σ.D σ.ans (.cm e i y u) w → (∀ o ∈ R.opened, o.p = r.1 → o.at σ.s ≠ i) →
      ∃ x, (x, w) ∈ σ.D ∧ ¬ Opened n (tt x) := fun i y u v no => by
    have no : ∀ c, (rcId e i, c) ∉ σ.D := fun c q => let ⟨o, a, b, c⟩ := X.W.rcS _ e i c he q; no o a b c
    have wf := rc_wf (G := (· ∈ σ.h.plans)) (i := i) (List.mem_of_getElem? he)
    refine ⟨_, v.resolve_right ?_, X.C.cm_closed (X.C.fresh wf.1 (X.C.closed (by simp [wf.2])) fun y c q =>
      no y.2 (q.eq (.inl (by simp [wf.2])) ▸ c))⟩
    rintro ⟨-, -, _, _, _, _, _, _, c, q, -, -, g, -⟩; cases q; exact no c g
  have tg : ∀ (t : Bool) p, p ∈ r.2.pairs → (if t then p.2 else p.1) = w → (¬ t → ∀ o ∈ R.opened, o.p = r.1 → o.i.isNone) →
      ∃ x, (x, w) ∈ σ.D ∧ ¬ Opened n (tt x) := fun t p mp q no => by
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.1 mp
    have ok : i < e.q.n := by rwa [b.2.2.1, n1] at lt
    have v := I.rel r m e he (.tg i t) ok
    rw [show word r.2 (.tg i t) = w by simp [word, List.getD, lt, q]] at v
    rcases ord_cases (E := ET) e ok with ⟨j, x, -, c⟩ | ⟨j, y, -, c⟩
    · rw [rid_in c] at v; exact ⟨_, v.mem (.inl Tag.noConfusion), X.C.closed Tag.noConfusion⟩
    rw [rid_out c] at v; cases t
    · exact cm _ _ _ v fun o a b => by simp [Opd.at, Option.isNone_iff_eq_none.1 (no nofun o a b)]
    · exact ⟨_, v.mem (.inl Tag.noConfusion), X.C.closed Tag.noConfusion⟩
  rcases d with d | ⟨d, no⟩ | ⟨rfl, no⟩
  · obtain ⟨p, a, q⟩ := List.mem_map.1 d; exact tg true p a q (absurd rfl ·)
  · obtain ⟨p, a, q⟩ := List.mem_map.1 d; exact tg false p a q fun _ => no
  · exact cm _ _ _ (I.rel r m e he .cms trivial) fun o a b => by
      obtain ⟨i, q⟩ := Option.isSome_iff_exists.1 (no o a b); simp [Opd.at, q]
theorem gameE (hP : P.Ok) (st : ∀ m : Pair U, Step P S rs ω N m) : ∀ (A : Adv2 U) {R B pl sh o}, RecOk P R sh o →
    Sim N ω tt sh o (fun s h => gameT P S rs (sideE P (fun _ R => .look fun B => .out (!s && ¬ RL P R B)) s A R) h B) (Inv P ET ω R B pl)
  | .out _, _, _, _, _, _, k => (Sim.ret false).mono fun σ n i F => ⟨i, fun _ _ u => by
    simpa only [sideE, gameT, rels i (i.rd hP k F), not_true, decide_false, Bool.and_false] using u⟩
  | .ask c A, _, _, _, _, _, k =>
    let ⟨v, g⟩ := ask_det hP k c.1 c.2
    .ask (fun σ n i F => ⟨g σ n i F, i.hear v⟩) (gameE hP st (A v) k)
  | .look A, _, B, _, _, _, k => gameE hP st (A B) k
  | .boxS x w D A, R, B, pl, _, _, k => by
    refine (asks (B := B) (pl := pl) hP k D [] fun vs => (gameE hP st A (pl := pl) k).weak fun σ n i _ => ?_).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    unfold Box.addS; split
    · exact ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, i.1.6, i.1.7⟩
    · exact i.1
  | .boxV x w D A, R, B, pl, _, _, k => by
    refine (asks (B := B) (pl := pl) hP k D [] fun vs => (gameE hP st A (pl := pl) k).weak fun σ n i _ => ?_).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    unfold Box.addV; split
    swap; exact i.1
    refine ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, List.forall_mem_cons.2 ⟨.inr fun y m => ?_, i.1.6⟩, i.1.7⟩
    rcases List.mem_cons.1 (‹∀ y ∈ x.outs, _› y m) with rfl | q
    · exact .head _
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 q
    exact List.cons_subset_cons 0 (by simpa using i.2) (look_mem D vs _)
  | .move m A, R, B, pl, _, _, k => by
    refine (cms (B := B) (pl := pl) hP k _ [] fun cm => ?_).weak fun σ n i _ => ⟨i, by simp⟩
    split
    swap; exact .ret false
    rename_i c
    refine (st m R B pl cm _ _ (fun s r h B => gameT P S rs (sideE P (fun _ R => .look fun B => .out (!s && ¬ RL P R B)) s (A r) (R.after m r)) h B) k c.1 c.2.1 c.2.2
      fun r B' _ _ _ k' => gameE hP st (A r) k').weak fun σ n i _ => ⟨i.1, fun t a ha x e => ?_⟩
    have := i.2 (x, cm x) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2
      ⟨t, by cases t <;> simp, List.mem_filterMap.2 ⟨a, ha, e⟩⟩)))
    exact ⟨this.1, fun n => this.2 σ n i.1⟩
theorem one_treeE (hP : P.Ok) (st : ∀ rs (m : Pair U), Step P S rs ω N m) (A : Adv2 U) : ∃ t : Tr, t.WF [] [] ∧
    ∀ s b n, Fix ω [] [] n → UB N ω b (play P S (sideE P (fun _ R => .look fun B => .out (!s && ¬ RL P R B)) s A ⟨[], [], [], [], [], []⟩)) [] [] n (t.ev N s b []) := by
  obtain ⟨t, w, h⟩ := start (U := U) (P := P) (S := S) (rs := []) (ω := ω) (N := N) (List.range S.nk)
    (K := fun s rs => gameT P S rs (sideE P (fun _ R => .look fun B => .out (!s && ¬ RL P R B)) s A ⟨[], [], [], [], [], []⟩) ⟨[], [], []⟩ ⟨[], [], []⟩) List.nodup_range fun rs => by
      obtain ⟨t, w, h⟩ := gameE hP (st rs) A (R := ⟨[], [], [], [], [], []⟩) (B := ⟨[], [], []⟩) (pl := fun _ _ => 0)
        (sh := []) (o := []) ⟨nofun, nofun, nofun, nofun, nofun, rfl, nofun⟩
      refine ⟨t, w, fun b σ n i F => ?_⟩
      have e : σ.L (tm P (envT S [])) = σ.L (tm P (envT S rs)) := List.map_congr_left fun y m => by
        obtain ⟨a, -, e⟩ := i.2.2 y m; rw [e]; rfl
      rw [Hid.Fix, e] at F; rw [e, ← i.2.1]
      have r := fun y m => (i.2.2 y m).choose_spec.2
      refine h b σ n ⟨⟨by rw [i.2.1]; rfl, by rw [i.1]; rfl, by rw [i.2.1], nofun, by rw [i.2.1]; exact .nil⟩, fun y m => r y m ▸ trivial,
        ⟨fun _ _ _ m => (nomatch r _ m), nofun, fun _ _ _ _ m => by simp [i.2.1] at m, nofun, by rw [i.2.1]; nofun, nofun⟩,
        fun y m => .inl (r y m ▸ .head _), nofun, nofun, nofun⟩ F
  exact ⟨t, w, fun s b n F => h b ⟨s, [], ⟨[], [], []⟩, [], []⟩ n ⟨rfl, rfl, nofun⟩ F⟩
theorem never {E s} (A : Adv2 U) : ∀ R h B, gameR P S E (sideE P (fun _ _ => .look fun _ => .out false) s A R) h B = false := by
  induction A with
  | move m k ih => intro R h B; simp only [sideE, gameR, run_cm]; split; exacts [ih .., rfl]
  | _ => intros; simp only [sideE, gameR, *]
variable {Tb : M.Table} {S' : Scheme Nat} {dc : Nat}
theorem not_twisted (hP : P.Ok) (hT : Tb.Ok) {H b} (re : Reach P Tb S' dc H b) (C : Clean H b.L)
    (rl : (R.rels, R.ots) = (b.rel.map fun ρ => (ρ.1, ρ.2.1), b.ots)) (q : ∀ w ∈ b.descs, Ans H b w → probe w ∈ B.v) (k : RL P R B) :
    ¬ Twisted P Tb H R b := by
  obtain ⟨rl, ro⟩ := Prod.mk.inj rl
  rintro ⟨c, ch, d, x, m, w, no⟩
  simp only [RL, rl, List.map_map, List.flatMap_map] at k
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  simp only [List.forall_mem_map] at k1 k2 k3 k4 k5
  refine no (held hP hT (re.good C) (clean_ag (on_ag _) C) d (Hd := fun w => Hidden R w ∨ ¬ Ans H b w)
    ⟨k1, k2, k3, fun ρ m j hj => .inl (k4 ρ m j hj), nofun⟩ (fun w a g => ?_) m (fun _ g => .inl (.inl (ro ▸ g))) w)
  have a := a.mono (on_ag' _) fun _ => id
  have g := g.resolve_right (· a)
  have g' : w ∈ b.descs := List.mem_append.2 (g.imp (ro ▸ ·) fun ⟨r, m, g⟩ => by
    obtain ⟨ρ, m', rfl⟩ := List.mem_map.1 (rl ▸ m :)
    refine List.mem_flatMap.2 ⟨ρ, m', ?_⟩
    simp only [Form.shows, List.mem_append, List.mem_flatMap, List.mem_map] at g ⊢
    rcases g with g | ⟨p, u, rfl⟩ | ⟨⟨p, u, rfl⟩, -⟩ | ⟨rfl, -⟩
    exacts [.inl (.inl g), .inl (.inr ⟨p, u, by simp⟩), .inl (.inr ⟨p, u, by simp⟩), .inr (.head _)])
  rcases k5 _ (q w g' a) with ⟨_, mr, j, hj, e⟩ | e
  swap; · exact e w (.head _) g
  obtain ⟨ρ, mρ, rfl⟩ := List.mem_map.1 mr
  have a := (congrArg Inst.prev e).symm.trans (congrArg Inst.A e); have z := congrArg Inst.first e
  have := (k2 ρ mρ ρ mρ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) j hj a).2
  rw [pred_mod' hj] at this
  simp [probe, Form.inst] at z; simp [z] at this; omega
theorem twisted_le (hP : P.Ok) (hS : S.Correct) (hT : Tb.Ok) (hN : 0 < N) (A : AdvStep U)
    (b : ∀ s, Bounded N Q (if s then Z1 else Z0) (ideal (playB P Tb S' dc S A s) .init) fun _ => none)
    (c : ∀ s, Counted N Q (ideal (playB P Tb S' dc S A s) .init) fun _ => none)
    (a : Asks N (real (playStep P Tb S' dc S true A false)) (fun _ => none) Q) : ∃ s₀, ∀ s, s₀ ⊆ s →
    Ex N s (fun ω => if realStep P Tb S' dc S (fun H _ R b => Twisted P Tb H R b) A false ω then 1 else 0) ≤
      2 * Q * (Z0 + Z1) / N + Q * (Q / N) := by
  refine ⟨(real (playB P Tb S' dc S A false)).supp N ++ (real (playStep P Tb S' dc S true A false)).supp N, fun s hs => ?_⟩
  have h := two_sides hN _ _ (b false) (c false) (b true) (c true) fun ω _ =>
    let ⟨t, w, h⟩ := one_treeE (ω := ω) (N := N) hP (steps hP) (comp P Tb S' dc false A .init)
    ⟨_, _, fun n F => ⟨h false true n F, h true false n F⟩, t.sides hN w⟩
  rw [playB, playB, pr_real hP hS hN _ s (List.append_subset.1 hs).1, pr_real hP hS hN _ _ fun _ => id] at h
  simp only [Bool.not_true, Bool.false_and, never, Bool.false_eq_true, if_false, if_true, Ex_const hN, sub_zero] at h
  refine (flag_le hP hS hN A a s (List.append_subset.1 hs).2 fun ω => ?_).trans (add_le_add h le_rfl)
  exact same (ρ := (· → ·)) (E := envR S ω) hT id (fun _ _ _ => nofun) (fun v R h b B re C rl q t => by
    exact decide_eq_true (p := ¬ RL P R B) fun k => not_twisted hP hT re C rl q k (of_decide_eq_true t)) A _ _ _ ⟨[], [], []⟩ .init nofun ⟨nofun, nofun⟩ rfl
end PrunedLedger
