import Ledger.LazySampling
/-! Bad in the ideal game: its probability is at most QZ/N. -/
namespace Hide
open Function
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat}

/-- Probability of output b with no flag raised. -/
def prg (N : Nat) (b : Bool) : O τ → Table τ → ℚ
  | .ret a, _ => if a = b then 1 else 0
  | .ask c k, T => match T c with
    | some v => prg N b (k v) T
    | none => avg N fun v => prg N b (k v) (update T c (some v))
  | .coin k, T => avg N fun v => prg N b (k v) T
  | .note _ _ k, T => prg N b k T
  | .flag x _ k, T => if x then 0 else prg N b k T
/-- Probability of a flag, cut at the counters. -/
def pb (N Q Z : Nat) : O τ → Table τ → ℚ
  | .ret _, _ => 0
  | .ask c k, T => match T c with
    | some v => pb N Q Z (k v) T
    | none => avg N fun v => pb N Q Z (k v) (update T c (some v))
  | .coin k, T => avg N fun v => pb N Q Z (k v) T
  | .note q z k, T => if q ≤ Q ∧ z ≤ Z then pb N Q Z k T else 0
  | .flag x q k, T => if q ≤ Q then if x then 1 else pb N Q Z k T else 0
theorem pr_le_prg (hN : 0 < N) (b) (p : O τ) : ∀ T, Bounded N Q Z p T → Counted N Q p T →
    pr N b p T ≤ prg N b p T + pb N Q Z p T := by
  induction p with
  | ret a => intro T _ _; simp [pr, prg, pb]
  | ask c k ih =>
    intro T; simp only [pr, prg, pb, Bounded, Counted]; cases T c with
    | some v => exact ih v T
    | none => intro h h'; rw [← avg_add]; exact avg_mono fun v hv => ih v _ (h v hv) (h' v hv)
  | coin k ih => intro T h h'; simp only [pr, prg, pb]; rw [← avg_add]; exact avg_mono fun v hv => ih v _ (h v hv) (h' v hv)
  | note q z k ih => intro T h h'; simp only [pr, prg, pb, h.1, h.2.1, and_self, ite_true]; exact ih T h.2.2 h'
  | flag x q k ih =>
    intro T h h'; simp only [pr, prg, pb, h'.1, ite_true]
    cases x
    · exact ih T h h'.2
    · have := pr_add hN k T; have := pr_nonneg hN true k T; have := pr_nonneg hN false k T
      cases b <;> simp <;> linarith
theorem prg_eager (hN : 0 < N) (b) (p : O τ) : ∀ (T : Table τ) (s : List (K τ Nat)), (∀ c v, T c = some v → v < N) →
    (∀ c ∈ p.supp N, T c = none → c ∈ s) →
    prg N b p T = Ex N s fun ω => prg N b p fun c => some ((T c).getD (ω c)) := by
  induction p with
  | ret a => intro T s _ _; exact (Ex_const hN _ _).symm
  | coin k ih =>
    intro T s hT hs; simp only [prg]; rw [Ex_avg]
    exact avg_congr fun v hv => ih v T s hT fun c hc => hs c (List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, hc⟩)
  | note q z k ih => exact ih
  | flag x q k ih =>
    intro T s hT hs; cases x
    · exact ih T s hT hs
    · exact (Ex_const hN _ _).symm
  | ask c k ih =>
    intro T s hT hs
    have sub : ∀ v < N, ∀ x ∈ (k v).supp N, x ∈ (O.ask c k).supp N := fun v hv x hx =>
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, hx⟩)
    simp only [prg]
    cases h : T c with
    | some v => exact ih v T s hT fun x hx => hs x (sub v (hT c v h) x hx)
    | none =>
      rw [Ex_front s c (hs c (by simp [O.supp]) h)]
      refine avg_congr fun v hv => ?_
      rw [ih v _ (s.erase c)]
      · congr 1; funext ω
        have : (fun x => some ((update T c (some v) x).getD (ω x))) = fun x => some ((T x).getD (update ω c v x)) := by
          funext x; by_cases e : x = c
          · subst e; simp [h]
          · simp [update_of_ne e]
        simp [this]
      · intro x u; by_cases e : x = c
        · subst e; simp; rintro rfl; exact hv
        · rw [update_of_ne e]; exact hT x u
      · intro x hx; by_cases e : x = c
        · subst e; simp
        · rw [update_of_ne e]; exact fun h => (List.mem_erase_of_ne e).2 (hs x (sub v hv x hx) h)

/-- shared facts on a new node and on a node that opens -/
theorem WF.new {ρ : St τ} {G} (w1 : WF ρ G) {c : K τ Ref} (ok : ∀ r ∈ c.args, Ok ρ r) (hp : c.plain = none)
    (hl : ρ.tab.lookup c = none) :
    WF { ρ with tab := (c, .s ρ.next) :: ρ.tab, sec := ρ.next :: ρ.sec, next := ρ.next + 1 } G := by
  have hk : ∀ e ∈ ρ.tab, e.1 ≠ c := fun e he x => by
    have := List.lookup_eq_none_iff.1 hl e he; simp [x] at this
  have np : ∀ p : K τ Nat, c = p.map .w → simT ρ.prog G p = none := fun p x => by
    by_contra hn
    obtain ⟨⟨t, a, rfl⟩, _⟩ := w1.dom p hn
    rw [x, plain_call] at hp; cases hp
  have up : ∀ r, Ok ρ r → Ok { ρ with tab := (c, .s ρ.next) :: ρ.tab, sec := ρ.next :: ρ.sec, next := ρ.next + 1 } r := by
    intro r hr; cases r; exact hr; exact List.mem_cons_of_mem _ hr
  have nn : ρ.next ∉ ρ.sec := fun x => lt_irrefl _ (w1.lt _ x)
  refine ⟨fun e he => ?_, w1.dom, ?_, fun e he => ?_, List.nodup_cons.2 ⟨nn, w1.sn⟩, fun i hi => ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨fun r hr => up r (ok r hr), by rintro i ⟨⟩; simp⟩
    · exact ⟨fun r hr => up r ((w1.ok e he).1 r hr), fun i hi => List.mem_cons_of_mem _ ((w1.ok e he).2 i hi)⟩
  · refine List.nodup_cons.2 ⟨fun x => ?_, w1.nd⟩
    obtain ⟨e, he, x⟩ := List.mem_map.1 x; exact hk e he x
  · rcases List.mem_cons.1 he with rfl | he
    · exact np
    · exact w1.sep e he
  · rcases List.mem_cons.1 hi with rfl | hi
    · simp
    · have := w1.lt i hi; simp only; omega
omit [DecidableEq τ] in
theorem WF.pick {σ : St τ} {G} (w : WF σ G) {p r l} (hp : pick σ.tab = some (p, r, l)) : ∃ t a, p = .call t a ∧
    (p.map .w, r) ∈ σ.tab ∧ (∀ n ∈ a, n ∈ σ.seen) ∧ l.Sublist σ.tab ∧ (∀ x ∈ l, x.1 ≠ p.map .w) ∧
    l.length + 1 = σ.tab.length ∧ (∀ x ∈ σ.tab, x = (p.map .w, r) ∨ x ∈ l) ∧ σ.prog p = none ∧ G p = none := by
  obtain ⟨l1, l2, c, e, rfl, hc⟩ := pick_some _ hp
  obtain ⟨rfl, t, a, rfl⟩ := plain_some hc
  have hm : ((K.call t a).map Ref.w, r) ∈ σ.tab := by rw [e]; simp
  have fr := w.sep _ hm (.call t a) rfl
  simp only [simT, Option.or_eq_none_iff] at fr
  refine ⟨t, a, rfl, hm, fun n hn => (w.ok _ hm).1 (.w n) (List.mem_map_of_mem hn), by rw [e]; simp, ?_,
    by rw [e]; simp; omega, fun x hx => by rw [e] at hx; simp at hx ⊢; tauto, fr⟩
  have := w.nd; rw [e, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at this
  exact fun x hx y => this.1 (List.mem_map.2 ⟨x, hx, y⟩)
omit [DecidableEq τ] in
theorem Closed.ne {σ : St τ} (cl : Closed σ) (t a) : ∀ e ∈ σ.tab, e.1 ≠ (K.call t a).map .w := fun e he x => by
  have := cl e he; rw [x, plain_call] at this; cases this

structure WB (σ : St τ) (G : Table τ) : Prop where
  wf : WF σ G
  pts : ∀ c ∈ σ.pts, G c ≠ none
  val : ∀ c v, G c = some v → v ∈ σ.seen ∧ v ∉ σ.drawn
  dr : ∀ v ∈ σ.drawn, v ∈ σ.seen
def potN (Q Z : Nat) (σ : St τ) : Nat := (Z + σ.sec.length - σ.next) * Q + σ.drawn.length * (Q - (σ.seen.card + σ.rep))
def Lb (N Q Z : Nat) (σ : St τ) (G : Table τ) (I : O τ) : Prop := pb N Q Z I G ≤ (potN Q Z σ : ℚ) / N
theorem divN {a b : Nat} (h : a ≤ b) : (a : ℚ) / N ≤ (b : ℚ) / N :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
theorem avg_hit (hN : 0 < N) (s : Finset Nat) (I : Nat → ℚ) (a b : Nat) (h : ∀ v, I v ≤ (if v ∈ s then 1 else 0) + (a : ℚ) / N)
    (e : s.card + a ≤ b) : avg N I ≤ (b : ℚ) / N := by
  refine (avg_mono fun v _ => h v).trans ?_
  rw [avg_add, avg_const hN]
  refine (add_le_add (avg_mem s) le_rfl).trans ?_
  rw [← add_div]; exact_mod_cast divN e
omit [DecidableEq τ] in
theorem pot_le {σ σ' : St τ} (e1 : Z + σ'.sec.length - σ'.next = Z + σ.sec.length - σ.next) (e2 : σ'.drawn = σ.drawn)
    (h : σ.seen ⊆ σ'.seen) (h' : σ.rep ≤ σ'.rep) : potN Q Z σ' ≤ potN Q Z σ := by
  have := Finset.card_le_card h
  unfold potN; rw [e1, e2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
omit [DecidableEq τ] in
theorem WB.see {σ : St τ} {G} (w : WB σ G) (l) : WB (σ.see l) G :=
  ⟨w.wf.see l, w.pts, fun c v h => ⟨Finset.mem_union_left _ (w.val c v h).1, (w.val c v h).2⟩,
    fun v h => Finset.mem_union_left _ (w.dr v h)⟩
theorem Lb.see {σ : St τ} {G I} (l) (h : Lb N Q Z (σ.see l) G I) : Lb N Q Z σ G I :=
  h.trans (divN (pot_le rfl rfl Finset.subset_union_left le_rfl))
theorem pot0 (a : Nat) : (0 : ℚ) ≤ (a : ℚ) / N := by positivity

theorem lb_look (hN : 0 < N) {σ : St τ} {G} (w : WB σ G) (cl : Closed σ) {t a} (ha : ∀ n ∈ a, n ∈ σ.seen)
    {k : Nat → St τ → O τ} (h : ∀ v G', WB (σ.got (.call t a) v) G' → Lb N Q Z (σ.got (.call t a) v) G' (k v (σ.got (.call t a) v))) :
    Lb N Q Z σ G (σ.look (.call t a) k) := by
  have le : ∀ v, potN Q Z (σ.got (.call t a) v) ≤ potN Q Z σ := fun v =>
    pot_le rfl rfl (Finset.subset_insert _ _) (by simp only [St.got]; split <;> omega)
  have old : ∀ v, (σ.prog (.call t a) = none → G (.call t a) ≠ none) → WB (σ.got (.call t a) v) G := fun v x =>
    ⟨w.wf.got _ _, fun c hc => by
      simp only [St.got] at hc; split at hc
      · rcases Finset.mem_insert.1 hc with rfl | hc; exact x ‹_›; exact w.pts c hc
      · exact w.pts c hc,
    fun c u h => ⟨Finset.mem_insert_of_mem (w.val c u h).1, (w.val c u h).2⟩, fun u h => Finset.mem_insert_of_mem (w.dr u h)⟩
  unfold St.look LeakSimulator.H
  cases hp : σ.prog (.call t a) with
  | some v =>
    simp only [Lb, St.flag, pb]; split
    · rw [if_neg (by simp)]; exact (h v G (old v (by simp [hp]))).trans (divN (le v))
    · exact pot0 _
  | none =>
    cases hg : G (.call t a) with
    | some v =>
      simp only [Lb, St.flag, pb, hg]; split
      · rw [if_neg (by simp [(w.val _ _ hg).2])]; exact (h v G (old v (by simp [hg]))).trans (divN (le v))
      · exact pot0 _
    | none =>
      have np : K.call t a ∉ σ.pts := fun x => w.pts _ x hg
      have cnt : ∀ v, (σ.got (.call t a) v).seen.card + (σ.got (.call t a) v).rep = σ.seen.card + σ.rep + 1 := fun v => by
        by_cases x : v ∈ σ.seen <;> simp [St.got, hp, np, x] <;> omega
      simp only [Lb, St.flag, pb, hg, cnt]
      by_cases hq : σ.seen.card + σ.rep + 1 ≤ Q
      · refine avg_hit hN σ.drawn.toFinset _
          ((Z + σ.sec.length - σ.next) * Q + σ.drawn.length * (Q - (σ.seen.card + σ.rep + 1))) _ (fun v => ?_) ?_
        · by_cases x : v ∈ σ.drawn
          · rw [if_pos hq, if_pos (by simp [x]), if_pos (by simp [x])]; exact le_add_of_nonneg_right (pot0 _)
          · have := h v (update G (.call t a) (some v)) ⟨(w.wf.add ha (.refl _) (cl.ne t a) rfl rfl rfl (simT_G hp)).got _ _,
              fun c hc => by
                by_cases e : c = .call t a
                · subst e; simp
                · rw [update_of_ne e]; exact w.pts c (by simpa [St.got, hp, e] using hc),
              fun c u => by
                by_cases e : c = .call t a
                · subst e; simp; rintro rfl; exact ⟨Finset.mem_insert_self _ _, x⟩
                · rw [update_of_ne e]; exact fun h => ⟨Finset.mem_insert_of_mem (w.val c u h).1, (w.val c u h).2⟩,
              fun u h => Finset.mem_insert_of_mem (w.dr u h)⟩
            simp only [Lb, potN, cnt] at this
            rw [if_pos hq, if_neg (by simp [x]), if_neg (by simp [x]), zero_add]; exact this
        · have := List.toFinset_card_le σ.drawn
          unfold potN
          rw [show Q - (σ.seen.card + σ.rep) = Q - (σ.seen.card + σ.rep + 1) + 1 by omega, Nat.mul_succ]; omega
      · simp only [hq, ite_false, avg_const hN]; exact pot0 _

theorem lb_node (hN : 0 < N) {σ : St τ} {G} (w : WB σ G) (cl : Closed σ) {c : K τ Ref} (hc : ∀ r ∈ c.args, Live σ r)
    {k : Ref → St τ → O τ} (h : ∀ r σ' G', WB σ' G' → Closed σ' → Ext σ σ' → Live σ' r → Lb N Q Z σ' G' (k r σ')) :
    Lb N Q Z σ G (node c σ k) := by
  apply Lb.see (c.args.filterMap Ref.word)
  have w1 := w.see (c.args.filterMap Ref.word)
  have ok := ok_see hc
  have ex : Ext σ (σ.see (c.args.filterMap Ref.word)) := ⟨fun _ h => h, le_rfl⟩
  have cl1 : Closed (σ.see (c.args.filterMap Ref.word)) := cl
  unfold node
  generalize σ.see (c.args.filterMap Ref.word) = ρ at *
  cases hp : c.plain with
  | some p =>
    obtain ⟨rfl, t, a, rfl⟩ := plain_some hp
    exact lb_look hN w1 cl1 (fun n hn => ok (.w n) (List.mem_map_of_mem hn)) fun v G' w' =>
      h (.w v) _ G' w' cl1 ex (by rintro i ⟨⟩)
  | none =>
    cases hl : ρ.tab.lookup c with
    | some r =>
      simp only [hl]
      have hm : (c, r) ∈ ρ.tab := by
        obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 hl; rw [e]; simp
      exact h r ρ G w1 cl1 ex (w1.wf.ok _ hm).2
    | none =>
      simp only [hl]
      exact (h (.s ρ.next) _ G ⟨w1.wf.new ok hp hl, w1.pts, w1.val, w1.dr⟩ (fun e he => by
          rcases List.mem_cons.1 he with rfl | he; exact hp; exact cl1 e he)
        ⟨fun i hi => List.mem_cons_of_mem _ (ex.1 hi), Nat.le_succ_of_le ex.2⟩ (by rintro i ⟨⟩; simp)).trans
        (divN (pot_le (by simp only [List.length_cons]; omega) rfl subset_rfl le_rfl))
mutual
theorem lb_ev (hN : 0 < N) : ∀ (x : Tm τ) {σ : St τ} {G} (_ : WB σ G) (_ : Closed σ) {k : Ref → St τ → O τ}
    (_ : ∀ r σ' G', WB σ' G' → Closed σ' → Ext σ σ' → Live σ' r → Lb N Q Z σ' G' (k r σ')), Lb N Q Z σ G (evI x σ k)
  | .w n, σ, G, w, cl, k, h => by
    simp only [evI]; exact h (.w n) σ G w cl ⟨fun _ h => h, le_rfl⟩ (by rintro i ⟨⟩)
  | .atom i, σ, G, w, cl, k, h => by simp only [evI]; exact lb_node hN w cl (c := .atom i) (by simp [K.args]) h
  | .h t a, σ, G, w, cl, k, h => by
    simp only [evI]
    exact lb_evs hN a w cl fun rs σ' G' w' cl' ex lv => lb_node hN w' cl' (c := .call t rs) lv
      fun r σ2 G2 w2 cl2 ex2 => h r σ2 G2 w2 cl2 (ex.trans ex2)
theorem lb_evs (hN : 0 < N) : ∀ (a : List (Tm τ)) {σ : St τ} {G} (_ : WB σ G) (_ : Closed σ) {k : List Ref → St τ → O τ}
    (_ : ∀ rs σ' G', WB σ' G' → Closed σ' → Ext σ σ' → (∀ r ∈ rs, Live σ' r) → Lb N Q Z σ' G' (k rs σ')),
    Lb N Q Z σ G (evIs a σ k)
  | [], σ, G, w, cl, k, h => by simp only [evIs]; exact h [] σ G w cl ⟨fun _ h => h, le_rfl⟩ (by simp)
  | x :: a, σ, G, w, cl, k, h => by
    simp only [evIs]
    refine lb_ev hN x w cl fun r σ' G' w' cl' ex lv => lb_evs hN a w' cl' fun rs σ2 G2 w2 cl2 ex2 lv2 =>
      h (r :: rs) σ2 G2 w2 cl2 (ex.trans ex2) fun y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    exact lv.ext ex2; exact lv2 y hy
end
omit [DecidableEq τ] in
/-- a secret node gets a uniform word -/
theorem lb_new (hN : 0 < N) {σ : St τ} {i} (hi : i ∈ σ.sec) (hz : σ.next ≤ Z) (J : Nat → ℚ)
    (h : ∀ v ∉ σ.seen, ∃ σ' : St τ, σ'.sec = σ.sec.erase i ∧ σ'.next = σ.next ∧ σ'.drawn.length ≤ σ.drawn.length + 1 ∧
      σ.seen ⊆ σ'.seen ∧ σ'.rep = σ.rep ∧ J v ≤ (potN Q Z σ' : ℚ) / N) :
    avg N (fun v => if σ.seen.card + σ.rep ≤ Q then if decide (v ∈ σ.seen) then 1 else J v else 0) ≤ (potN Q Z σ : ℚ) / N := by
  by_cases hq : σ.seen.card + σ.rep ≤ Q
  · have := List.length_pos_of_mem hi
    refine avg_hit hN σ.seen _ ((Z + (σ.sec.length - 1) - σ.next) * Q + (σ.drawn.length + 1) * (Q - (σ.seen.card + σ.rep))) _
      (fun v => ?_) ?_
    · by_cases x : v ∈ σ.seen
      · rw [if_pos hq, if_pos (by simp [x]), if_pos x]; exact le_add_of_nonneg_right (pot0 _)
      · obtain ⟨σ', a, b, c, d, e, f⟩ := h v x
        rw [if_pos hq, if_neg (by simp [x]), if_neg x, zero_add]
        refine f.trans (divN ?_)
        have := Finset.card_le_card d
        unfold potN; rw [a, b, e, List.length_erase_of_mem hi]
        exact Nat.add_le_add_left (Nat.mul_le_mul c (by omega)) _
    · unfold potN
      rw [show Z + σ.sec.length - σ.next = Z + (σ.sec.length - 1) - σ.next + 1 by omega, Nat.succ_mul, Nat.succ_mul]; omega
  · simp only [hq, ite_false, avg_const hN]; exact pot0 _
theorem lb_settle (hN : 0 < N) {k : St τ → O τ} (h : ∀ σ' G', WB σ' G' → Closed σ' → Lb N Q Z σ' G' (k σ')) :
    ∀ (n : Nat) (σ : St τ) G, WB σ G → σ.tab.length ≤ n → Lb N Q Z σ G (settle n σ k)
  | 0, σ, G, w, hn => h σ G w fun e he => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)] at he; cases he
  | n + 1, σ, G, w, hn => by
    unfold settle
    cases hp : pick σ.tab with
    | none => exact h σ G w (pick_none _ hp)
    | some x =>
      obtain ⟨p, r, l⟩ := x
      obtain ⟨t, a, rfl, hm, ha, sub, hk, len, _, f1, f2⟩ := w.wf.pick hp
      cases r with
      | w v => exact lb_settle hN h n { σ with tab := l, prog := update σ.prog (.call t a) (some v) } G
                ⟨w.wf.add ha sub hk rfl rfl rfl simT_P, w.pts, w.val, w.dr⟩ (by simp only; omega)
      | s i =>
        simp only [Lb, St.note, pb]; split
        · rename_i x
          simp only [LeakSimulator.H, f1, pb, f2, St.flag]
          refine lb_new hN ((w.wf.ok _ hm).2 i rfl) x.2 _ fun v hv => ⟨_, ?_, ?_, ?_, ?_, ?_, lb_settle hN h n _ _
            ⟨(w.wf.add (σ' := { σ with tab := l, pts := insert (.call t a) σ.pts }) ha sub hk rfl rfl rfl (simT_G f1)).put hv,
              fun c hc => ?_, fun c u => ?_, fun u h => Finset.mem_insert_of_mem (w.dr u h)⟩ (by simp [St.put]; omega)⟩
          · rfl
          · rfl
          · exact Nat.le_succ _
          · exact Finset.subset_insert _ _
          · rfl
          · by_cases e : c = .call t a
            · subst e; simp
            · rw [update_of_ne e]; exact w.pts c (by simpa [St.put, e] using hc)
          · by_cases e : c = .call t a
            · subst e; simp; rintro rfl; exact ⟨Finset.mem_insert_self _ _, fun x => hv (w.dr _ x)⟩
            · rw [update_of_ne e]; exact fun h => ⟨Finset.mem_insert_of_mem (w.val c u h).1, (w.val c u h).2⟩
        · exact pot0 _
theorem lb_draw (hN : 0 < N) {σ : St τ} {G} (w : WB σ G) {i} (hi : i ∈ σ.sec) {k : Nat → St τ → O τ}
    (h : ∀ v σ' G', WB σ' G' → Closed σ' → Lb N Q Z σ' G' (k v σ')) :
    Lb N Q Z σ G (σ.note <| .coin fun v => σ.draw i v (k v)) := by
  simp only [Lb, St.note, pb]; split
  · rename_i x
    simp only [St.draw, pb, St.flag]
    refine lb_new hN hi x.2 _ fun v hv => ⟨_, ?_, ?_, ?_, ?_, ?_, lb_settle hN (h v) _ _ _
      ⟨(w.wf.mono (σ' := { σ with drawn := v :: σ.drawn }) rfl rfl rfl rfl subset_rfl).put hv, w.pts,
        fun c u h => ⟨Finset.mem_insert_of_mem (w.val c u h).1, fun x => ?_⟩, fun u h => ?_⟩ (by simp [St.put])⟩
    · rfl
    · rfl
    · exact le_rfl
    · exact Finset.subset_insert _ _
    · rfl
    · rcases List.mem_cons.1 x with rfl | x
      exact hv (w.val c u h).1; exact (w.val c u h).2 x
    · rcases List.mem_cons.1 h with rfl | h
      exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (w.dr u h)
  · exact pot0 _
theorem lb_play (hN : 0 < N) (p : Play τ) : ∀ (σ : St τ) G, WB σ G → Closed σ → Lb N Q Z σ G (ideal p σ) := by
  induction p with
  | ret a => intro σ G _ _; simp only [Lb, ideal, St.note, pb, ite_self]; exact pot0 _
  | ask t a k ih =>
    intro σ G w cl
    exact Lb.see a (lb_look (σ := σ.see a) hN (w.see a) cl (fun n hn => Finset.mem_union_right _ (by simpa using hn))
      fun v G' w' => ih v _ G' w' cl)
  | shw x k ih =>
    intro σ G w cl; rw [ideal]
    refine lb_ev hN x w cl fun r σ' G' w' cl' _ lv => ?_
    cases r with
    | w v => exact ih v σ' G' w' cl'
    | s i => exact lb_draw hN w' (lv i rfl) (k := fun v => ideal (k v)) fun v => ih v
  | dec x k ih =>
    intro σ G w cl; rw [ideal]
    refine lb_ev hN x w cl fun r σ' G' w' cl' _ lv => ?_
    cases r with
    | w v => exact ih v σ' G' w' cl'
    | s i => exact lb_draw hN w' (lv i rfl) (k := fun v => ideal (k v)) fun v => ih v
  | test x y k ih =>
    intro σ G w cl; rw [ideal]
    exact lb_ev hN x w cl fun r σ' G' w' cl' _ _ => lb_ev hN y w' cl' fun r' σ2 G2 w2 cl2 _ _ =>
      Lb.see _ (ih _ _ G2 (w2.see _) cl2)
omit [DecidableEq τ] in
theorem wf_init : WF (τ := τ) .init fun _ => none :=
  ⟨by simp [St.init], by simp [St.init, simT], by simp [St.init], by simp [St.init], by simp [St.init], by simp [St.init]⟩
/-- Bad has probability at most QZ/N in the ideal game. -/
theorem bad_le (hN : 0 < N) (p : Play τ) : pb N Q Z (ideal p .init) (fun _ => none) ≤ Q * Z / N := by
  have := lb_play (Q := Q) (Z := Z) hN p .init _ ⟨wf_init, by simp [St.init], by simp, by simp [St.init]⟩ (by simp [Closed, St.init])
  simpa [Lb, potN, St.init, mul_comm] using this
end Hide
