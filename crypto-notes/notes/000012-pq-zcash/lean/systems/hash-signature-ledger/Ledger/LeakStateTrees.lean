import Ledger.DisciplineOnPlays
import Ledger.IdealToBound
/-! Properties of the trees of the first game along Leak's states. -/
namespace PrunedLedger
open Hide KeyedHops Classical Function
variable {H : Hash Nat} {Φ : T1 → Prop} {L : List (T × Nat)} {an : List Nat}
local notation "ω" => om H fun _ => 0
theorem simH {σ : St Tag} {p k} : prg 1 true (LeakSimulator.H σ.prog p k) (Tω ω) = prg 1 true (k (ans H σ p)) (Tω ω) := by
  unfold LeakSimulator.H ans; cases σ.prog p <;> simp [prg, Tω]
def Br (H : Hash Nat) (Φ : T1 → Prop) (o : O Tag) (t : T1) : Prop := prg 1 true o (Tω (om H fun _ => 0)) ≤ 0 → Φ t
section
variable (pre : ∀ p, Φ (.pre p))
include pre
theorem br_look {σ p ko kt} (h : ∀ v σ, Br H Φ (ko v σ) (kt v σ)) : Br H Φ (σ.look p ko) (look1 H σ p kt) := by
  intro g; rw [St.look, simH] at g; unfold look1; split
  · exact pre _
  · rename_i c; simp only [St.flag, prg, c, decide_false] at g; exact h _ _ g
theorem br_node {c σ ko kt} (h : ∀ r σ, Br H Φ (ko r σ) (kt r σ)) : Br H Φ (node c σ ko) (node1 H c σ kt) := by
  unfold node node1
  generalize σ.see (c.args.filterMap Ref.word) = ρ
  cases c.plain with
  | some p => exact br_look pre fun v σ => h _ _
  | none => dsimp only; cases ρ.tab.lookup c <;> exact h _ _
end
mutual
theorem br_ev (pre : ∀ p, Φ (.pre p)) : ∀ (x : T) {σ ko kt} (_ : ∀ r σ, Br H Φ (ko r σ) (kt r σ)), Br H Φ (evI x σ ko) (ev1 H x σ kt)
  | .w _, _, _, _, h => by simp only [evI, ev1]; exact h _ _
  | .atom _, _, _, _, h => by simp only [evI, ev1]; exact br_node pre h
  | .h _ a, _, _, _, h => by simp only [evI, ev1]; exact br_evs pre a fun _ _ => br_node pre h
theorem br_evs (pre : ∀ p, Φ (.pre p)) : ∀ (a : List T) {σ ko kt} (_ : ∀ r σ, Br H Φ (ko r σ) (kt r σ)), Br H Φ (evIs a σ ko) (evs1 H a σ kt)
  | [], _, _, _, h => by simp only [evIs, evs1]; exact h _ _
  | x :: a, _, _, _, h => by simp only [evIs, evs1]; exact br_ev pre x fun _ _ => br_evs pre a fun _ _ => h _ _
end
noncomputable def leaf (Φ : T1 → Prop) (t : T1) : O Tag := .ret (decide (¬ Φ t))
theorem br_leaf {t} : Br H Φ (leaf Φ t) t := fun g => by
  by_contra c; simp [leaf, prg, c] at g; exact absurd g (by norm_num)
theorem leaf_le {t : T1} {G} (h : Φ t) : prg 1 true (leaf Φ t) G ≤ 0 := by simp [leaf, prg, h]
theorem p_ev (pre : ∀ p, Φ (.pre p)) (x : T) {σ} (w : IV ω σ L an) (cl : Closed σ) {k}
    (h : ∀ r σ', IV ω σ' L an → Closed σ' → ExtInv ω σ σ' → Res (SI ω σ') x r → Φ (k r σ')) : Φ (ev1 H x σ k) :=
  br_ev pre x (fun _ _ => br_leaf) (ue_ev le_rfl x w cl fun r σ' a b c _ d => leaf_le (h r σ' a b c d))
theorem p_look (pre : ∀ p, Φ (.pre p)) {σ : St Tag} (i : IV ω σ L an) (cl : Closed σ) {t a} {k}
    (h : ∀ v σ', IV ω σ' L (v :: an) → Closed σ' → ExtInv ω σ σ' → SI ω σ' ((K.call t a).map .w) (.w v) → Φ (k v σ')) :
    Φ (look1 H (σ.see a) (.call t a) k) :=
  br_look pre (fun _ _ => br_leaf) (ue_look (σ := σ.see a) le_rfl (i.see a) cl
    (fun n hn => Finset.mem_union_right _ (by simpa using hn)) fun v σ' a b c d => leaf_le (h v σ' a b c d))

/-- IV while nodes open -/
structure IVm (H : Hash Nat) (σ : St Tag) (L : List (T × Nat)) (an : List Nat) : Prop where
  ok : ∀ e ∈ σ.tab, (∀ r ∈ e.1.args, Ok σ r) ∧ Live σ e.2
  dom : ∀ c, simT σ.prog (Gs (om H fun _ => 0) σ) c ≠ none → (∃ t a, c = .call t a) ∧ ∀ n ∈ c.args, n ∈ σ.seen
  sn : σ.sec.Nodup
  lt : ∀ i ∈ σ.sec, i < σ.next
  uq : σ.tab.Pairwise fun e e' => ∀ j, e.2 = .s j → e'.2 ≠ .s j
  dr : σ.drawn = L.map (·.2)
  nd : (0 :: σ.drawn).Nodup
  ds : ∀ v ∈ 0 :: σ.drawn, v ∈ σ.seen
  l1 : ∀ e ∈ L, Res (SI (om H fun _ => 0) σ) e.1 (.w e.2)
  l2 : ∀ c v, ((c, Ref.w v) ∈ σ.tab ∨ ∃ p : K Tag Nat, c = p.map .w ∧ σ.prog p = some v) →
    ∃ e ∈ L, KeyR (SI (om H fun _ => 0) σ) e.1 c ∧ e.2 = v
  an : ∀ v ∈ an, v ∈ σ.seen ∧ (v ∈ σ.drawn → ∃ p, σ.prog p = some v)
theorem ivm {σ} (w : IV ω σ L an) : IVm H σ L an :=
  ⟨w.wf.ok, w.wf.dom, w.wf.sn, w.wf.lt, (List.pairwise_map.1 w.wf.nd).imp_of_mem fun {a b} m m' ne j e e' =>
    ne (w.uq _ _ j (e ▸ m) (e' ▸ m')), w.dr, w.nd, w.ds, w.l1, w.l2, w.an⟩
theorem IVm.iv {σ} (w : IVm H σ L an) (cl : Closed σ) (nd : (σ.tab.map (·.1)).Nodup) : IV ω σ L an :=
  ⟨⟨w.ok, w.dom, nd, fun e m c q => by
      by_contra n; obtain ⟨⟨t, a, rfl⟩, -⟩ := w.dom c n; exact cl.ne t a e m q, w.sn, w.lt⟩,
    fun c c' i m m' => by
      by_contra n
      have : ∀ l : List (K Tag Ref × Ref), l.Pairwise (fun e e' => ∀ j, e.2 = .s j → e'.2 ≠ .s j) → (c, .s i) ∈ l → (c', .s i) ∈ l → False := by
        intro l; induction l with
        | nil => nofun
        | cons e l ih =>
          intro p m m'; rw [List.pairwise_cons] at p
          rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with q | m'
          exacts [n (congrArg Prod.fst q).symm, p.1 _ m' i rfl rfl, p.1 _ m i (q ▸ rfl) rfl, ih p.2 m m']
      exact this _ w.uq m m',
    w.dr, w.nd, w.ds, w.l1, w.l2, w.an⟩
def opn1 (H : Hash Nat) (σ : St Tag) (p : K Tag Nat) (i : Nat) (l : List (K Tag Ref × Ref)) : St Tag := { σ with tab := l, pts := insert p σ.pts }.put i (ans H σ p)
theorem IVm.step {σ p i l} (w : IVm H σ L an) (hp : pick σ.tab = some (p, .s i, l)) (f1 : σ.prog p = none) :
    IVm H (opn1 H σ p i l) L an ∧ l.length + 1 = σ.tab.length ∧ l.Sublist σ.tab ∧ (p.map .w, .s i) ∈ σ.tab ∧ (∃ t a, p = .call t a) ∧
    (∀ c r, SI ω σ c r → SI ω (opn1 H σ p i l) (c.map (Ref.put i (ans H σ p))) (r.put i (ans H σ p))) ∧ ∀ x ∈ l, x.2 ≠ .s i := by
  obtain ⟨l1, l2, c, e, rfl, hc⟩ := pick_some _ hp
  obtain ⟨rfl, t, a, rfl⟩ := plain_some hc
  have hm : ((K.call t a).map Ref.w, Ref.s i) ∈ σ.tab := by rw [e]; simp
  have sub : (l1 ++ l2).Sublist σ.tab := by rw [e]; simp
  have av : ans H σ (.call t a) = ω (.call t a) := by simp [ans, f1]
  have no : ∀ x ∈ l1 ++ l2, x.2 ≠ .s i := by
    have := w.uq; rw [e, List.pairwise_append, List.pairwise_cons] at this
    exact fun x m => (List.mem_append.1 m).elim (fun m q => this.2.2 x m _ (.head _) i q rfl) fun m => this.2.1.1 x m i rfl
  have b : simT σ.prog (Gs ω (opn1 H σ (.call t a) i (l1 ++ l2))) = update (simT σ.prog (Gs ω σ)) (.call t a) (some (ω (.call t a))) := by
    rw [gs_ins (σ := σ) (p := .call t a) rfl, simT_G f1]
  have o : simT σ.prog (Gs ω σ) (.call t a) = none ∨ simT σ.prog (Gs ω σ) (.call t a) = some (ω (.call t a)) := by
    simp only [simT, f1, Gs, Option.none_or]; split <;> simp
  have m : ∀ c r, SI ω σ c r → SI ω (opn1 H σ (.call t a) i (l1 ++ l2)) (c.map (Ref.put i (ans H σ (.call t a)))) (r.put i (ans H σ (.call t a))) := by
    rintro c r (g | ⟨t', vs, v', rfl, g, rfl⟩)
    · rw [e, List.mem_append, List.mem_cons, or_left_comm, ← List.mem_append] at g
      rcases g with g | g
      · cases g; exact .inr ⟨t, a, _, put_pl .., (congrFun b _).trans (update_self ..), by simp [Ref.put, av]⟩
      · exact .inl (List.mem_map.2 ⟨_, g, rfl⟩)
    · exact .inr ⟨t', vs, v', put_pl .., (congrFun b _).trans (upd_keep o g), put_w ..⟩
  generalize hv : ans H σ (.call t a) = v at m
  have lv : ∀ r j, Ref.put i v r = .s j → r = .s j ∧ j ≠ i := fun r j q => by
    unfold Ref.put at q; split at q; cases q; subst q; exact ⟨rfl, by rintro rfl; contradiction⟩
  refine ⟨⟨fun x hx => ?_, fun c hc => ?_, w.sn.erase _, fun j hj => w.lt j (List.mem_of_mem_erase hj),
    List.pairwise_map.2 ((w.uq.sublist sub).imp fun h j a b => h j (lv _ _ (hv ▸ a)).1 (lv _ _ (hv ▸ b)).1), w.dr, w.nd,
    fun u hu => Finset.mem_insert_of_mem (w.ds u hu), fun x hx => put_w i v x.2 ▸ Res.map (put_w i v) m _ _ (w.l1 x hx), ?_,
    fun u hu => ⟨Finset.mem_insert_of_mem (w.an u hu).1, (w.an u hu).2⟩⟩, by rw [e]; simp; omega, sub, hm, ⟨_, _, rfl⟩, m, no⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have k := w.ok y (sub.subset hy)
    rw [hv]
    refine ⟨fun r hr => ?_, fun j q => (List.mem_erase_of_ne (lv _ _ q).2).2 (k.2 j (lv _ _ q).1)⟩
    simp only [K.args_map] at hr
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.1 hr
    have := k.1 r0 h0
    unfold Ref.put; split
    · exact hv ▸ Finset.mem_insert_self _ _
    · cases r0 with
      | w n => exact Finset.mem_insert_of_mem this
      | s j => exact (List.mem_erase_of_ne (by rintro rfl; contradiction)).2 this
  · erw [b] at hc
    by_cases q : c = .call t a
    · subst q; exact ⟨⟨_, _, rfl⟩, fun n hn => Finset.mem_insert_of_mem ((w.ok _ hm).1 (.w n) (List.mem_map_of_mem hn))⟩
    · rw [update_of_ne q] at hc; exact (w.dom c hc).imp_right fun h n hn => Finset.mem_insert_of_mem (h n hn)
  · rintro c u (g | ⟨p, rfl, g⟩)
    · obtain ⟨c0, rfl, g2 | ⟨g2, _⟩⟩ := put_mem g
      · obtain ⟨x, hx, k, ev⟩ := w.l2 c0 u (.inl (sub.subset g2)); exact ⟨x, hx, hv ▸ k.map (put_w _ _) m, ev⟩
      · exact absurd rfl (no _ g2)
    · obtain ⟨x, hx, k, ev⟩ := w.l2 _ u (.inr ⟨p, rfl, g⟩); exact ⟨x, hx, put_pl i v p ▸ k.map (put_w _ _) m, ev⟩
theorem p_settle' {k} (J : St Tag → Prop)
    (st : ∀ σ p i l, IVm H σ L an → J σ → pick σ.tab = some (p, .s i, l) → σ.prog p = none → J (opn1 H σ p i l))
    (bad : Φ .stop ∨ ∀ σ, IVm H σ L an → J σ → (∀ p, σ.prog p = none) ∧ (∀ p v l, pick σ.tab ≠ some (p, .w v, l)) ∧
      (Closed σ → (σ.tab.map (·.1)).Nodup))
    (h : ∀ σ, IV ω σ L an → Closed σ → J σ → Φ (k σ)) : ∀ n σ, IVm H σ L an → J σ → σ.tab.length ≤ n → Φ (settle1 H n σ k) := by
  have fin : ∀ σ, IVm H σ L an → J σ → Closed σ → Φ (if (σ.tab.map (·.1)).Nodup then k σ else .stop) := fun σ w j cl => by
    split
    · exact h σ (w.iv cl ‹_›) cl j
    · exact bad.elim id fun b => absurd ((b σ w j).2.2 cl) ‹_›
  intro n; induction n with
  | zero => exact fun σ w j hn => fin σ w j fun e he => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)] at he; cases he
  | succ n ih =>
    intro σ w j hn; unfold settle1; split
    · exact fin σ w j (pick_none _ ‹_›)
    · exact bad.elim id fun b => absurd ‹_› ((b σ w j).2.1 _ _ _)
    · rename_i p i l hp; split
      · exact bad.elim id fun b => absurd ((b σ w j).1 p) ‹_›
      · have f := not_not.1 ‹_›
        have := w.step hp f
        exact ih _ this.1 (st _ _ _ _ w j hp f) (by simp only [St.put, List.length_map]; omega)
theorem p_settle (stop : Φ .stop) {k} (h : ∀ σ, IV ω σ L an → Closed σ → Φ (k σ)) (n σ) (w : IV ω σ L an)
    (hn : σ.tab.length ≤ n) : Φ (settle1 H n σ k) :=
  p_settle' (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (.inl stop) (fun σ a b _ => h σ a b) n σ (ivm w) trivial hn
end PrunedLedger
