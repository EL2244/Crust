import PrunedLedger.ReleasedRoots
import PrunedLedger.HidingBound
import Ledger.PlaySizeBounds
/-! The game of steps is the Adv2 game up to a break; a break is rare -/
namespace PrunedLedger.M
open Hide
variable {U N Q : Nat} {P : Rows} {T : Table} {S' : Scheme Nat} {S : Setup} {dc : Nat} {E : Env U Nat} {s : Bool}
  {R : Rec U} {h : Hon U Nat} {B : Box} {b : Bx} {en : Bool → Rec U → Adv U}
theorem side_eq (A : Adv2 U) : ∀ R, side2 P s A R = sideE P (fun v _ => .out v) s A R := by
  induction A <;> intro R <;> simp only [side2, sideE, *]
theorem run_askL : ∀ D (k : Hash Nat → Adv2 U),
    gameR P S E (sideE P en s (askL D k) R) h B = gameR P S E (sideE P en s (k (on E.H D)) R) h B
  | [], _ => rfl
  | c :: D, k => (run_askL D _).trans (by
    congr 3; funext t a; by_cases e : (t, a) = c
    · subst e; simp [on, Call.val]
    · simp [on, e])
theorem run_cm : ∀ l (k : (Note Nat → Nat) → Adv U),
    gameR P S E (askCm l k) h B = gameR P S E (k fun x => if x ∈ l then (x.tri E.H).cm E.H else 0) h B
  | [], _ => rfl
  | c :: D, k => (run_cm D _).trans (by
    congr 2; funext x; by_cases e : x = c
    · subst e; simp [Call.val, Tri.cm, Note.tri]
    · simp [e])
theorem run_box (b : Bx) : ∀ (l : List Inst) B, ∃ B' : Box, (∀ en (k : Adv2 U), gameR P S E (sideE P en s (l.foldr (.boxV · default b.L) k) R) h B =
    gameR P S E (sideE P en s k R) h B') ∧ B'.m = B.m ∧ B.v ⊆ B'.v ∧ ∀ x ∈ l, (∀ w ∈ x.outs, Ans E.H b w) → x ∈ B'.v
  | [], B => ⟨B, fun _ _ => rfl, rfl, fun _ => id, nofun⟩
  | x :: l, B => by
    obtain ⟨B', e, μ, u, v⟩ := run_box b l (B.addV P E.H x default b.L)
    refine ⟨B', e, μ.trans ?_, fun y m => u ?_, List.forall_mem_cons.2 ⟨fun q => u ?_, v⟩⟩ <;> unfold Box.addV
    · split <;> rfl
    · split; exacts [.tail _ m, m]
    · erw [if_pos q]; exact .head _
def Kept (P : Rows) (b : Bx) (B : Box) : Prop := ∀ ρ ∈ b.rel, ∀ j < ρ.2.1.eff.c, ρ.2.1.inst (P.of ρ.2.1.eff.ext) ρ.2.2 j ∈ B.v
theorem move_box (m : Pair U) : let r := moveR P S E h B (m.move s); let r0 := moveR P S E h ⟨[], [], B.m⟩ (m.move s)
    r.1 = r0.1 ∧ r.2.1 = r0.2.1 ∧ r.2.2.m = r0.2.2.m ∧ (Kept P b B → Kept P (b.after m r.1) r.2.2) := by
  cases m with
  | plan => simp only [Pair.move, moveR]; split <;> exact ⟨rfl, rfl, rfl, id⟩
  | release p ch ℓ fee =>
    simp only [Pair.move, moveR]; split
    · exact ⟨rfl, rfl, rfl, id⟩
    rename_i Y e
    simp only [Option.bind_eq_some_iff, proveForm, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨_, -, -, ⟨-, -, v⟩, rfl⟩ := e
    exact ⟨rfl, rfl, rfl, fun k => List.forall_mem_cons.2 ⟨fun j hj => List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_filter.2 ⟨List.mem_range.2 hj, decide_eq_true (v j hj)⟩)), fun ρ m j hj => List.mem_append_right _ (k ρ m j hj)⟩⟩
  | _ => exact ⟨rfl, rfl, rfl, id⟩
theorem mined_of (hT : T.Ok) {H c ch} (d : Derived P T H b c ch)
    (v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, x.2.inst (T.at x.1) 0 j ∈ B.v.map ({ · with an := 0 })) : Mined P B ch := by
  refine ⟨d.1, fun x m => ?_⟩
  obtain ⟨a, l⟩ := d.shape hT m
  by_cases q : (T.at x.1).C ≤ x.2.pairs.length
  · exact ⟨a, _, q, l, v x m⟩
  refine ⟨a, _, le_rfl, Nat.le_mul_of_pos_left _ a, fun j hj => ?_⟩
  have : chunk { P.toParams with C := x.2.pairs.length } x.2.pairs j = chunk (T.at x.1) x.2.pairs j := by
    cases j with
    | zero => simp [chunk]; omega
    | succ j => simp only [chunk, Nat.succ_mul]; rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]; simp
  simpa only [Form.inst, this] using v x m j hj
theorem fair_box {B' cm} {m : Pair U} (f : R.Fair P B cm m) (g : ∀ ch ∈ chains m, Mined P B' ch) : R.Fair P B' cm m := by
  cases m with
  | credit x => rintro (_ | _); exacts [g _ (.head _), g _ (.tail _ (.head _))]
  | release => exact ⟨g _ (.head _), f.2⟩
  | _ => exact f
theorem cell_mem {m : Pair U} {ch x j} (a : ch ∈ chains m) (c : x ∈ forms ch) (hj : j < x.2.eff.c) :
    x.2.inst (T.at x.1) 0 j ∈ cellsOf T m :=
  List.mem_flatMap.2 ⟨ch, a, List.mem_flatMap.2 ⟨x, c, List.mem_map_of_mem (List.mem_range.2 hj)⟩⟩
theorem mined (hT : T.Ok) {H c ch} (r : Reach P T S' dc H b) (C : Clean H b.L) (d : Derived P T (on H b.L) b c ch) (k : Kept P b B)
    (v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, (∀ w ∈ (x.2.inst (T.at x.1) 0 j).outs, Ans H b w) → x.2.inst (T.at x.1) 0 j ∈ B.v) :
    Mined P B ch := mined_of hT d fun x m j hj => (d.cell (r.good C) (clean_ag (on_ag _) C) m hj).elim
  (fun ⟨ρ, a, i, hi, e⟩ => List.mem_map.2 ⟨_, k ρ a i hi, e.symm⟩)
  fun q => List.mem_map.2 ⟨_, v x m j hj fun w mw => (q w mw).mono (on_ag' _) fun _ => id, rfl⟩
local notation "cp" => comp P T S' dc
local notation "o" => fun v _ => Adv.out v
theorem same (hT : T.Ok) {fin} {ρ : Bool → Bool → Prop} (z : ρ false false) (z' : ∀ R h B, ρ false (gameR P S E (en false R) h B))
    (he : ∀ v R h b B, Reach P T S' dc E.H b → Clean E.H b.L → (R.rels, R.ots) = (b.rel.map fun ρ => (ρ.1, ρ.2.1), b.ots) →
      (∀ w ∈ b.descs, Ans E.H b w → probe w ∈ B.v) → ρ (fin v R b) (gameR P S E (en v R) h B))
    (A : AdvStep U) : ∀ R h b B, Reach P T S' dc E.H b → Kept P b B → Clean E.H b.L → (R.rels, R.ots) = (b.rel.map fun ρ => (ρ.1, ρ.2.1), b.ots) →
    gameR P S E (sideE P o s (cp true A b) R) h B = false →
    ρ (gameStep P T S' dc S fin E s A R h b B.m) (gameR P S E (sideE P en s (cp false A b) R) h B) := by
  induction A with
  | out v =>
    intro R h b B re _ C rl _
    obtain ⟨B', e, -, -, q⟩ := run_box (P := P) (S := S) (E := E) (s := s) (R := R) (h := h) b (b.descs.map probe) B
    rw [comp, e, sideE, Bool.not_false, Bool.and_true]
    exact he v R h b B' re C rl fun w m a => q _ (List.mem_map_of_mem m) (by simpa [probe, Inst.outs] using a)
  | ask c k ih => exact fun R h b B => ih _ R h b B
  | put r x D k ih =>
    intro R h b B re ke _ rl; simp only [comp, run_askL, gameStep]; split
    exacts [ih _ _ _ _ _ (.put r x (.list D re)) (fun ρ m => ke ρ ((put_L x).2.1 ▸ m :))
      (by rw [(put_L x).1]; exact clean_ag (on_ag' _) ‹_›) (by rw [(put_L x).2.1, (put_L x).2.2]; exact rl), nofun]
  | move m c D k ih =>
    intro R h b B re ke _ rl; simp only [comp, run_askL, gameStep]
    by_cases C : Clean (on E.H (D ++ b.L)) (D ++ b.L)
    swap; · rw [if_neg C]; nofun
    by_cases d : ∀ ch ∈ chains m, Derived P T (on E.H (D ++ b.L)) (b.list D) c ch
    swap; · intro _; rw [if_pos C, if_neg d, if_neg fun q => d q.1]; exact z' ..
    obtain ⟨B', e, μ, u, v⟩ := run_box (P := P) (S := S) (E := E) (s := s) (R := R) (h := h) (b.list D) (cellsOf T m) B
    have ke' : Kept P (b.list D) B' := fun ρ q j hj => u (ke ρ q j hj)
    simp only [if_pos C, if_pos d]; erw [e, e]
    simp only [sideE, gameR, run_cm]
    obtain ⟨e1, e2, e4, e3⟩ := move_box (P := P) (S := S) (E := E) (s := s) (h := h) (B := B') (b := b.list D) m
    split
    · rename_i q
      rw [if_pos ⟨d, q.1, q.2.1, fair_box q.2.2 fun ch a => mined_of hT (d ch a) fun x g j hj =>
        List.mem_map.2 ⟨_, cell_mem a g hj, rfl⟩⟩, ← μ, ← e1, ← e2, ← e4]
      refine ih _ _ _ _ _ ?_ (e3 ke') ?_ ?_ <;> unfold Bx.after
      · split; exacts [.rel _ (.list D re), .ots _ (.list D re), .list D re]
      · split <;> exact clean_ag (on_ag' _) C
      · generalize (moveR P S E h B' (m.move s)).1 = r
        unfold Rec.after; split <;> first | exact rl | exact congrArg (Prod.map (_ :: ·) id) rl | exact congrArg (Prod.map id (_ ++ ·)) rl | (rename_i q' q; split; exacts [(q _ _ _ _ _ _ rfl rfl).elim, (q' _ _ rfl rfl).elim, rl])
    · rename_i q
      intro _; rw [if_neg fun g => q ⟨g.2.1, g.2.2.1, fair_box g.2.2.2 fun ch a =>
        mined hT (.list D re) (clean_ag (on_ag' _) C) (d ch a) ke' fun x g j hj => v _ (cell_mem a g hj)⟩]; exact z
theorem no_flag (i : ∀ L, Clean E.H L) (A : AdvStep U) : ∀ R h b B, gameR P S E (sideE P o s (cp true A b) R) h B = false := by
  induction A with
  | out v =>
    intro R h b B
    obtain ⟨B', e, -⟩ := run_box (P := P) (S := S) (E := E) (s := s) (R := R) (h := h) b (b.descs.map probe) B
    rw [comp, e]; simp [sideE, gameR]
  | ask c k ih => exact ih _
  | put r x D k ih => intro R h b B; simp only [comp, run_askL, if_pos (clean_ag (on_ag _) (i _)), ih]
  | move m c D k ih =>
    intro R h b B; simp only [comp, run_askL, if_pos (clean_ag (on_ag _) (i _))]; split
    swap; · rfl
    obtain ⟨B', e, -⟩ := run_box (P := P) (S := S) (E := E) (s := s) (R := R) (h := h) (b.list D) (cellsOf T m) B
    erw [e]; simp only [sideE, gameR, run_cm]; split
    exacts [ih .., rfl]
/-- ω extends t, is injective and never 0 -/
def Ext (t : Hide.Table Tag) (ω : K Tag Nat → Nat) : Prop := (∀ c v, t c = some v → ω c = v) ∧ ω.Injective ∧ ∀ c, ω c ≠ 0
instance : Countable (K Tag Nat) := Function.Injective.countable
  (f := fun | .atom i => Sum.inl i | .call t a => Sum.inr (t, a)) (by rintro (_ | _) (_ | _) e <;> simp_all)
theorem birthday (hN : 0 < N) (p : O Tag) : ∀ t (l : List Nat) q, Asks N p t q → l.length + q ≤ Q →
    (∀ c v, t c = some v → v ∈ l ∧ v ≠ 0 ∧ ∀ c', t c' = some v → c = c') → (∀ ω, Ext t ω → p.run ω = false) →
    pr N true p t ≤ q * (Q / N) := by
  induction p with
  | ret a =>
    intro t l q _ _ w f
    obtain ⟨enc, he⟩ := Countable.exists_injective_nat (K Tag Nat)
    have : a = false := f (fun c => (t c).getD (l.sum + 1 + enc c)) ⟨fun c v e => by simp [e], fun c c' e => by
      cases x : t c <;> cases y : t c' <;> simp only [x, y, Option.getD_none, Option.getD_some] at e
      · exact he (by omega)
      · have := le_sum' (w _ _ y).1; omega
      · have := le_sum' (w _ _ x).1; omega
      · exact (w _ _ x).2.2 _ (e ▸ y), fun c => by
      cases x : t c <;> simp only [x, Option.getD_none, Option.getD_some]
      exacts [by omega, (w _ _ x).2.1]⟩
    simp only [pr, this, Bool.false_eq_true, if_false]; positivity
  | ask c k ih =>
    intro t l q a le w f
    simp only [Asks, pr] at a ⊢
    cases e : t c with
    | some v => rw [e] at a; exact ih v t l q a le w fun ω x => x.1 c v e ▸ f ω x
    | none =>
      rw [e] at a; obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.1.ne'
      refine (avg_mono (g := fun v => (if v ∈ (0 :: l).toFinset then 1 else 0) + q * (Q / N)) fun v hv => ?_).trans ?_
      · split
        · have := pr_add hN (k v) (Function.update t c (some v)); have := pr_nonneg hN false (k v) (Function.update t c (some v))
          have : (0 : ℚ) ≤ q * (Q / N) := by positivity
          linarith
        rename_i n; simp only [List.mem_toFinset, List.mem_cons, not_or] at n
        rw [zero_add]
        refine ih v _ (v :: l) q (a.2 v hv) (by simp; omega) (fun x u g => ?_) fun ω x => ?_
        · simp only [Function.update_apply] at g ⊢
          split at g
          · cases g; refine ⟨.head _, n.1, fun y g => ?_⟩
            split at g; exacts [by simp [*], absurd (w _ _ g).1 n.2]
          · refine ⟨.tail _ (w _ _ g).1, (w _ _ g).2.1, fun y g' => ?_⟩
            split at g'; exacts [by cases g'; exact absurd (w _ _ g).1 n.2, (w _ _ g).2.2 _ g']
        · rw [← x.1 c v (by simp)]
          exact f ω ⟨fun y u g => x.1 y u (by rw [Function.update_of_ne (by rintro rfl; simp [e] at g), g]), x.2⟩
      · rw [avg_add, avg_const hN]
        have c1 : (((0 :: l).toFinset.card : ℚ)) / N ≤ Q / N := div_le_div_of_nonneg_right
          (Nat.cast_le.2 ((List.toFinset_card_le _).trans (by simp; omega))) (by positivity)
        have := avg_mem (N := N) (0 :: l).toFinset
        push_cast; linarith
  | _ => exact fun _ _ _ a => a.elim
theorem Ex_add (x : List (K Tag Nat)) : ∀ f g, Ex N x (fun ω => f ω + g ω) = Ex N x f + Ex N x g := by
  induction x with
  | nil => intros; rfl
  | cons a x ih => intro f g; simp only [Ex, ih, avg_add]
theorem flag_le (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : AdvStep U)
    (a : Asks N (real (playStep P T S' dc S true A s)) (fun _ => none) Q) (x) (hx : (real (playStep P T S' dc S true A s)).supp N ⊆ x)
    {f g : (K Tag Nat → Nat) → Bool} (i : ∀ ω, gameR P S (envR S ω) (sideE P o s (cp true A .init) ⟨[], [], [], [], [], []⟩)
      ⟨[], [], []⟩ ⟨[], [], []⟩ = false → f ω → g ω) :
    Ex N x (fun ω => if f ω then 1 else 0) ≤ Ex N x (fun ω => if g ω then 1 else 0) + Q * (Q / N) := by
  have k := birthday (Q := Q) hN _ _ [] Q a (by simp) nofun fun ω e => by
    rw [(real_run _ _).1, playStep, play_eq hP hS, Adv2.side, side_eq]
    exact no_flag (E := envR S ω) (fun _ => ⟨fun c _ c' _ q => by have := e.2.1 q; simp at this; exact Prod.ext this.1 this.2,
      fun _ _ => e.2.2 _⟩) ..
  rw [playStep, pr_real hP hS hN _ x hx, Adv2.side, side_eq] at k
  refine le_trans ?_ (add_le_add le_rfl k); rw [← Ex_add]; refine Ex_mono _ fun ω => ?_
  have := i ω
  split <;> split <;> split <;> simp_all
theorem one_side_step (hP : P.Ok) (hS : S.Correct) (hT : T.Ok) (hN : 0 < N) (A : AdvStep U)
    (a : Asks N (real (playStep P T S' dc S true A s)) (fun _ => none) Q) (x) (hx : (real (playStep P T S' dc S true A s)).supp N ⊆ x) :
    |Ex N x (fun ω => if realStep P T S' dc S (fun _ v _ _ => v) A s ω then 1 else 0) - Ex N x fun ω =>
      if gameR P S (envR S ω) ((cp false A .init).side P s) ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0| ≤ Q * (Q / N) := by
  have := fun ω => same (P := P) (S := S) (S' := S') (dc := dc) (E := envR S ω) (s := s) (en := o) (fin := fun v _ _ => v) hT rfl (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => rfl) A ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ _ ⟨[], [], []⟩ .init nofun ⟨nofun, nofun⟩ rfl
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', Adv2.side, side_eq]
  exact ⟨flag_le hP hS hN A a x hx fun ω q => (this ω q).symm.trans, flag_le hP hS hN A a x hx fun ω q => (this ω q).trans⟩
theorem Asks.mono (p : O Tag) : ∀ t q q', q ≤ q' → Asks N p t q → Asks N p t q' := by
  induction p with
  | ask c k ih =>
    intro t q q' l; simp only [Asks]; split
    exacts [ih _ _ _ _ l, fun a => ⟨by omega, fun v hv => ih _ _ _ _ (by omega) (a.2 v hv)⟩]
  | _ => exact fun _ _ _ _ => id
theorem asks_ask {c k q} (g : ∀ v t, Asks N (k v) t q) (t) : Asks N (.ask c k) t (q + 1) := by
  simp only [Asks]; split; exacts [Asks.mono _ _ _ _ (by omega) (g _ _), ⟨by omega, fun v _ => g _ _⟩]
mutual
theorem asks_ev : ∀ (x : Tm Tag) {k q}, (∀ v t, Asks N (k v) t q) → ∀ t, Asks N (evR x k) t (q + x.sz)
  | .w _, _, _, g => g _
  | .atom _, _, _, g => fun t => Asks.mono _ _ _ _ (by simp [Tm.sz]) (asks_ask g t)
  | .h _ a, _, _, g => fun t => Asks.mono _ _ _ _ (by simp only [Tm.sz]; omega) (asks_evs a (fun _ => asks_ask g) t)
theorem asks_evs : ∀ (a : List (Tm Tag)) {k q}, (∀ v t, Asks N (k v) t q) → ∀ t, Asks N (evRs a k) t (q + Tm.szs a)
  | [], _, _, g => g _
  | x :: a, _, _, g => fun t => Asks.mono _ _ _ _ (by simp only [Tm.szs]; omega) (asks_ev x (fun _ => asks_evs a fun _ => g _) t)
end
theorem small_asks (p : Play Tag) : ∀ c, Small p c → ∀ t, Asks N (real p) t c := by
  induction p with
  | ret => intros; trivial
  | ask t a k ih => exact fun c m t => Asks.mono _ _ _ _ (by have := m.1; omega) (asks_ask (fun v => ih v _ (m.2 v)) t)
  | shw x k ih | dec x k ih => exact fun c m t => Asks.mono _ _ _ _ (by have := m.1; omega) (asks_ev x (fun v => ih v _ (m.2 v)) t)
  | test x y k ih =>
    exact fun c m t => Asks.mono _ _ _ _ (by have := m.1; omega) (asks_ev x (fun _ => asks_ev y fun _ => ih _ _ (m.2 _)) t)
end PrunedLedger.M
