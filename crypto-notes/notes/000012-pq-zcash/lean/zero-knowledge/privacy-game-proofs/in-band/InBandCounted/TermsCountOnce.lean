import InBandCounted.UpToCollision
/-! # Up to the first collision each term counts once -/
namespace Hide
open Function
set_option linter.unusedSectionVars false
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat}
mutual
def Tm.parts : Tm τ → List (Tm τ) | .w n => [.w n] | .atom i => [.atom i] | .h t a => .h t a :: Tm.partss a
def Tm.partss : List (Tm τ) → List (Tm τ) | [] => [] | x :: a => x.parts ++ Tm.partss a
end
mutual
/-- the term holds a seed or coin -/
def Tm.hid : Tm τ → Bool | .w _ => false | .atom _ => true | .h _ a => Tm.hids a
def Tm.hids : List (Tm τ) → Bool | [] => false | x :: a => x.hid || Tm.hids a
end
def Room (Q Z : Nat) (D : List (Tm τ)) : Prop := D.length < Q ∧ D.countP (·.hid) ≤ Z
/-- on each run a list that grows from D holds all words and subterms met; it stays below Q, its hidden part within Z -/
def Met (Q Z : Nat) : Play τ → List (Tm τ) → Prop
  | .ret _, _ => True
  | .ask t a k, D => ∃ X, (Tm.h t (a.map .w)).parts ⊆ X ++ D ∧ Room Q Z (X ++ D) ∧ ∀ v, Met Q Z (k v) (X ++ D)
  | .shw x k, D | .dec x k, D => ∃ X, x.parts ⊆ X ++ D ∧ Room Q Z (X ++ D) ∧ ∀ v, Met Q Z (k v) (X ++ D)
  | .test x y k, D => ∃ X, x.parts ++ y.parts ⊆ X ++ D ∧ Room Q Z (X ++ D) ∧ ∀ v, Met Q Z (k v) (X ++ D)
abbrev SS (σ : St τ) (T : Table τ) : Rel τ := Step σ.tab (simT σ.prog T)
/-- sn: words seen or paid for; Y: terms paid for, not yet met -/
structure Kp (D : List (Tm τ)) (σ : St τ) (T : Table τ) (sn : Finset Nat) (Y : List (Tm τ)) : Prop where
  wf : WF σ T
  sub : σ.seen ⊆ sn
  val : ∀ c v, SS σ T c (.w v) → v ∈ sn
  pts : ∀ p, T p ≠ none → p ∈ σ.pts
  lit : ∀ n, .w n ∈ D → n ∈ sn
  cov : ∀ y ∈ D, y ∈ Y ∨ ∃ r, Res (SS σ T) y r
  q : sn.card + σ.sec.length + σ.rep + Y.length ≤ D.length + 1
  z : σ.next + Y.countP (·.hid) ≤ D.countP (·.hid)
variable {D Y : List (Tm τ)} {σ : St τ} {T : Table τ} {sn : Finset Nat}
theorem Kp.grow (k : Kp D σ T sn Y) : ∀ X, ∃ sn Y, Kp (X ++ D) σ T sn Y
  | [] => ⟨_, _, k⟩
  | x :: X => by
    obtain ⟨sn, Y, k⟩ := k.grow X
    have q := k.q; have z := k.z
    by_cases c : ∃ n, x = .w n
    · obtain ⟨n, rfl⟩ := c
      have := Finset.card_insert_le n sn
      exact ⟨insert n sn, Y, k.wf, k.sub.trans (Finset.subset_insert ..), fun c v h => Finset.mem_insert_of_mem (k.val c v h), k.pts,
        fun m h => (List.mem_cons.1 h).elim (fun e => by cases e; simp) fun h => Finset.mem_insert_of_mem (k.lit m h),
        List.forall_mem_cons.2 ⟨.inr ⟨_, rfl⟩, k.cov⟩, by simp only [List.cons_append, List.length_cons]; omega,
        by simp only [List.cons_append, List.countP_cons]; omega⟩
    · exact ⟨sn, x :: Y, k.wf, k.sub, k.val, k.pts, fun m h => k.lit m ((List.mem_cons.1 h).resolve_left fun e => c ⟨_, e.symm⟩),
        List.forall_mem_cons.2 ⟨.inl (.head _), fun y m => (k.cov y m).imp_left (.tail _)⟩,
        by simp only [List.cons_append, List.length_cons]; omega, by simp only [List.cons_append, List.countP_cons]; omega⟩
theorem Kp.func (k : Kp D σ T sn Y) (cl : Closed σ) : Func (SS σ T) := by
  rintro c r r' (g | ⟨t, vs, v, rfl, g, rfl⟩) (g' | ⟨t', vs', v', e, g', rfl⟩)
  · exact congrArg Prod.snd (List.inj_on_of_nodup_map k.wf.nd g g' rfl)
  · exact absurd e (cl.ne _ _ _ g)
  · exact absurd rfl (cl.ne _ _ _ g')
  · rw [w_inj e, g'] at g; cases g; rfl
theorem Kp.see (k : Kp D σ T sn Y) {l : List Nat} (h : ∀ n ∈ l, n ∈ sn) : Kp D (σ.see l) T sn Y :=
  ⟨k.wf.see l, Finset.union_subset k.sub fun n m => h n (List.mem_toFinset.1 m), k.val, k.pts, k.lit, k.cov, k.q, k.z⟩
theorem Kp.word (k : Kp D σ T sn Y) {y v} (m : y ∈ D) (h : Res (SS σ T) y (.w v)) : v ∈ sn := by
  cases y
  · cases h; exact k.lit _ m
  · exact k.val _ _ h
  · exact k.val _ _ h.choose_spec.2
theorem Kp.note (k : Kp D σ T sn Y) (f : Room Q Z D) : σ.seen.card + σ.sec.length ≤ Q ∧ σ.next ≤ Z ∧ σ.seen.card + σ.rep ≤ Q := by
  have := Finset.card_le_card k.sub; have := k.q; have := k.z; have := f.1; have := f.2; omega
theorem self_mem : ∀ x : Tm τ, x ∈ x.parts | .w _ | .atom _ | .h .. => .head _
mutual
theorem res_pub (cl : Closed σ) : ∀ (x : Tm τ) r, Res (SS σ T) x r → x.hid = false → ∃ v, r = .w v
  | .w _, _, e, _ => ⟨_, e⟩
  | .h t a, _, ⟨rs, e, g⟩, p => by
    obtain ⟨vs, rfl⟩ := ress_pub cl a rs e p
    exact g.elim (fun g => absurd rfl (cl.ne t vs _ g)) fun ⟨_, _, v, g⟩ => ⟨v, g.2.2⟩
theorem ress_pub (cl : Closed σ) : ∀ (a : List (Tm τ)) rs, Ress (SS σ T) a rs → Tm.hids a = false → ∃ vs : List Nat, rs = vs.map .w
  | [], _, e, _ => ⟨[], e⟩
  | x :: a, _, ⟨r, rs, e, g, g'⟩, p => by
    obtain ⟨v, rfl⟩ := res_pub cl x r g (Bool.or_eq_false_iff.1 p).1
    obtain ⟨vs, rfl⟩ := ress_pub cl a rs g' (Bool.or_eq_false_iff.1 p).2
    exact ⟨v :: vs, e⟩
end
def Nxt (D : List (Tm τ)) (σ : St τ) (T : Table τ) (σ' : St τ) (T' : Table τ) : Prop :=
  (∃ sn Y, Kp D σ' T' sn Y) ∧ Closed σ' ∧ Ext σ σ' ∧ ∀ c r, SS σ T c r → SS σ' T' c r
theorem Nxt.trans {σ' T' σ2 T2} (a : Nxt D σ T σ' T') (b : Nxt D σ' T' σ2 T2) : Nxt D σ T σ2 T2 :=
  ⟨b.1, b.2.1, a.2.2.1.trans b.2.2.1, fun c r h => b.2.2.2 c r (a.2.2.2 c r h)⟩
theorem res_key {S : Rel τ} {x c r} (a : KeyR S x c) (b : S c r) : Res S x r := by
  cases x; exacts [a.elim, by cases a; exact b, let ⟨rs, a, e⟩ := a; ⟨rs, a, e ▸ b⟩]
theorem up_node (k : Kp D σ T sn Y) (f : Room Q Z D) (cl : Closed σ) {x c} (m : x ∈ D) (a : KeyR (SS σ T) x c)
    (lv : ∀ r ∈ c.args, Live σ r) (w : ∀ n ∈ c.args.filterMap Ref.word, n ∈ sn) {κ : Ref → St τ → O τ}
    (h : ∀ r σ' T', Nxt D σ T σ' T' → Live σ' r → Res (SS σ' T') x r → Upto N Q Z (κ r σ') T') : Upto N Q Z (node c σ κ) T := by
  have k1 := k.see w; have ok := ok_see lv
  replace h : ∀ r σ' T', Nxt D (σ.see (c.args.filterMap Ref.word)) T σ' T' → Live σ' r → SS σ' T' c r → Upto N Q Z (κ r σ') T' :=
    fun r σ' T' n l g => h r σ' T' n l (res_key (a.mono n.2.2.2) g)
  replace cl : Closed (σ.see (c.args.filterMap Ref.word)) := cl
  replace a : KeyR (SS (σ.see (c.args.filterMap Ref.word)) T) x c := a
  unfold node
  generalize σ.see (c.args.filterMap Ref.word) = ρ at *
  have pay : (∀ r, ¬ SS ρ T c r) → ∃ Y' : List (Tm τ), Y'.length + 1 = Y.length ∧ Y'.countP (·.hid) + x.hid.toNat = Y.countP (·.hid) ∧
      ∀ {S' r}, (∀ c r, SS ρ T c r → S' c r) → S' c r → ∀ y ∈ D, y ∈ Y' ∨ ∃ r, Res S' y r := fun n => by
    obtain ⟨l, l', rfl⟩ := List.append_of_mem ((k1.cov x m).resolve_right fun ⟨r, g⟩ => by
      cases x
      exacts [a.elim, by cases a; exact n _ g, let ⟨_, a, e⟩ := a; let ⟨_, b, g⟩ := g
        n _ (e ▸ Ress.func (k1.func cl) _ _ _ b a ▸ g)])
    refine ⟨l ++ l', by simp; omega, by cases e : x.hid <;> simp [List.countP_cons, e]; omega, fun u g y my => ?_⟩
    rcases k1.cov y my with c | ⟨r, c⟩
    · simp only [List.mem_append, List.mem_cons] at c ⊢
      rcases c with c | rfl | c; exacts [.inl (.inl c), .inr ⟨_, res_key (a.mono u) g⟩, .inl (.inr c)]
    · exact .inr ⟨r, c.mono u⟩
  have q := k1.q; have z := k1.z
  cases hp : c.plain with
  | some p =>
    obtain ⟨rfl, t, a', rfl⟩ := plain_some hp
    have old : ∀ v b, simT ρ.prog T (.call t a') = some v →
        Upto N Q Z ((ρ.got (.call t a') v).flag b (κ (.w v) (ρ.got (.call t a') v))) T := fun v b e => by
      have g : SS ρ T _ (.w v) := .inr ⟨t, a', v, rfl, e, rfl⟩
      have k2 : Kp D (ρ.got (.call t a') v) T sn Y := ⟨k1.wf.got .., Finset.insert_subset (k1.val _ _ g) k1.sub, k1.val,
        fun p n => by simp only [St.got]; split; exacts [Finset.mem_insert_of_mem (k1.pts p n), k1.pts p n], k1.lit, k1.cov, by
          simp only [St.got]; rw [if_neg fun c => c.2.1 (k1.pts _ fun n => by simp [simT, c.1, n] at e)]; exact q, z⟩
      exact ⟨(k2.note f).2.2, fun _ => h _ _ T ⟨⟨_, _, k2⟩, cl, ⟨fun _ => id, le_rfl⟩, fun _ _ => id⟩ nofun g⟩
    simp only [St.look, LeakSimulator.H]; split
    · exact old _ _ (by simp [simT, *])
    rename_i e; simp only [Upto]; split
    · exact old _ _ (by simp [simT, *])
    rename_i e'; intro v _
    have nn : simT ρ.prog T (.call t a') = none := by simp [simT, e, e']
    obtain ⟨Y', y1, y2, y3⟩ := pay fun r g => g.elim (fun g => cl.ne t a' _ g rfl) fun ⟨_, _, _, a, b, _⟩ => by
      rw [← w_inj a, nn] at b; cases b
    have u : ∀ c r, SS ρ T c r → SS (ρ.got (.call t a') v) (update T (.call t a') (some v)) c r := fun c r =>
      .imp_right fun ⟨_, _, _, a, b, c⟩ => ⟨_, _, _, a, (simT_G e).symm ▸ upd_keep (.inl nn) b, c⟩
    have g : SS (ρ.got (.call t a') v) (update T (.call t a') (some v)) _ (.w v) :=
      .inr ⟨t, a', v, rfl, (simT_G e).symm ▸ update_self .., rfl⟩
    have k2 : Kp D (ρ.got (.call t a') v) (update T (.call t a') (some v)) (insert v sn) Y' :=
      ⟨(k1.wf.add (fun n hn => ok (.w n) (List.mem_map_of_mem hn)) (.refl _) (cl.ne t a') rfl rfl rfl (simT_G e)).got ..,
        Finset.insert_subset_insert _ k1.sub, fun c u g => ?_, fun p n => ?_, fun n m => Finset.mem_insert_of_mem (k1.lit n m),
        y3 u g, ?_, by show ρ.next + _ ≤ _; omega⟩
    · exact ⟨(k2.note f).2.2, fun _ => h _ _ _ ⟨⟨_, _, k2⟩, cl, ⟨fun _ => id, le_rfl⟩, u⟩ nofun g⟩
    · rcases g with g | ⟨_, _, _, a, b, ⟨⟩⟩; exact Finset.mem_insert_of_mem (k1.val _ _ (.inl g))
      erw [simT_G e, update_apply] at b; split at b
      exacts [by cases b; simp, Finset.mem_insert_of_mem (k1.val _ _ (.inr ⟨_, _, _, a, b, rfl⟩))]
    · rw [update_apply] at n; simp only [St.got, e, if_true, Finset.mem_insert]; split at n; exacts [.inl ‹_›, .inr (k1.pts p n)]
    · have := Finset.card_insert_le v sn
      simp only [St.got]; split; swap; omega
      rw [Finset.insert_eq_of_mem (k1.sub (And.right (And.right ‹_›)))]; omega
  | none =>
    cases hl : ρ.tab.lookup c with
    | some r =>
      have hm : (c, r) ∈ ρ.tab := by obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 hl; rw [e]; simp
      simp only [hl]; exact h r ρ T ⟨⟨_, _, k1⟩, cl, ⟨fun _ => id, le_rfl⟩, fun _ _ => id⟩ (k1.wf.ok _ hm).2 (.inl hm)
    | none =>
      obtain ⟨Y', y1, y2, y3⟩ := pay fun r g => g.elim (fun g => by simpa using List.lookup_eq_none_iff.1 hl _ g)
        fun ⟨_, _, _, a, _⟩ => by rw [a, plain_call] at hp; cases hp
      have hd : x.hid = true := by
        cases x; exacts [a.elim, rfl, Bool.of_not_eq_false fun p => let ⟨rs, a, e⟩ := a; let ⟨vs, b⟩ := ress_pub cl _ rs a p
          by rw [e, b] at hp; cases (plain_call _ vs).symm.trans hp]
      simp only [hl, hd, Bool.toNat_true] at y2 ⊢
      refine h _ _ T ⟨⟨sn, Y', k1.wf.new ok hp hl, k1.sub, fun d v g => k1.val d v (g.imp_left fun g : _ ∈ (c, Ref.s ρ.next) :: _ =>
        (List.mem_cons.1 g).resolve_left nofun), k1.pts, k1.lit, y3 (S' := Step ((c, .s ρ.next) :: ρ.tab) _)
        (fun _ _ => Or.imp_left (.tail _)) (Or.inl (.head _)),
        by simp only [List.length_cons]; omega, by simp only; omega⟩, List.forall_mem_cons.2 ⟨hp, cl⟩,
        ⟨fun _ => .tail _, Nat.le_succ _⟩, fun _ _ => .imp_left (.tail _)⟩ (by rintro i ⟨⟩; simp) (.inl (.head _))
theorem ress_word (k : Kp D σ T sn Y) : ∀ (a : List (Tm τ)) rs, Tm.partss a ⊆ D → Ress (SS σ T) a rs →
    ∀ n ∈ rs.filterMap Ref.word, n ∈ sn
  | [], _, _, e => by cases e; nofun
  | x :: a, _, s, ⟨r, rs, e, g, g'⟩ => by
    have := ress_word k a rs (List.append_subset.1 s).2 g'
    subst e; cases r; exacts [List.forall_mem_cons.2 ⟨k.word (s (List.mem_append_left _ (self_mem x))) g, this⟩, this]
mutual
theorem up_ev (f : Room Q Z D) : ∀ (x : Tm τ) {σ T sn Y κ}, Kp D σ T sn Y → Closed σ → x.parts ⊆ D →
    (∀ r σ' T', Nxt D σ T σ' T' → Live σ' r → Res (SS σ' T') x r → Upto N Q Z (κ r σ') T') → Upto N Q Z (evI x σ κ) T
  | .w _, _, _, _, _, _, k, cl, _, h => h _ _ _ ⟨⟨_, _, k⟩, cl, ⟨fun _ => id, le_rfl⟩, fun _ _ => id⟩ nofun rfl
  | .atom i, _, _, _, _, _, k, cl, s, h => up_node (c := .atom i) k f cl (s (.head _)) rfl nofun nofun h
  | .h t a, _, _, _, _, _, k, cl, s, h => by
    simp only [evI]
    exact up_evs f a k cl (fun _ m => s (.tail _ m)) fun rs σ' T' n lv g => let ⟨_, _, k'⟩ := n.1
      up_node (c := .call t rs) k' f n.2.1 (s (.head _)) ⟨rs, g, rfl⟩ lv (ress_word k' a rs (fun _ m => s (.tail _ m)) g)
        fun r σ2 T2 n2 => h r σ2 T2 (n.trans n2)
theorem up_evs (f : Room Q Z D) : ∀ (a : List (Tm τ)) {σ T sn Y κ}, Kp D σ T sn Y → Closed σ → Tm.partss a ⊆ D →
    (∀ rs σ' T', Nxt D σ T σ' T' → (∀ r ∈ rs, Live σ' r) → Ress (SS σ' T') a rs → Upto N Q Z (κ rs σ') T') →
    Upto N Q Z (evIs a σ κ) T
  | [], _, _, _, _, _, k, cl, _, h => h _ _ _ ⟨⟨_, _, k⟩, cl, ⟨fun _ => id, le_rfl⟩, fun _ _ => id⟩ nofun rfl
  | x :: a, _, _, _, _, _, k, cl, s, h => by
    simp only [evIs]
    exact up_ev f x k cl (List.append_subset.1 s).1 fun r σ' T' n lv g => let ⟨_, _, k'⟩ := n.1
      up_evs f a k' n.2.1 (List.append_subset.1 s).2 fun rs σ2 T2 n2 lv2 g2 => h _ σ2 T2 (n.trans n2)
        (List.forall_mem_cons.2 ⟨lv.ext n2.2.2.1, lv2⟩) ⟨r, rs, rfl, g.mono n2.2.2.2, g2⟩
end
/-- node i gets the new word v -/
theorem Kp.put (k : Kp D σ T sn Y) {i v σ' T'} (hi : i ∈ σ.sec) (hv : v ∉ σ.seen) (w : WF σ' T') (e1 : σ'.seen = σ.seen)
    (e2 : σ'.sec = σ.sec) (e3 : σ'.rep = σ.rep) (e4 : σ'.next = σ.next) (p : ∀ p, T' p ≠ none → p ∈ σ'.pts)
    (a : ∀ c r, SS σ T c r → SS σ' T' c r ∨ r = .s i ∧ SS σ' T' c (.w v))
    (b : ∀ c u, SS σ' T' c (.w u) → u = v ∨ SS σ T c (.w u)) : Kp D (σ'.put i v) T' (insert v sn) Y := by
  have m : ∀ c r, SS σ' T' c r → SS (σ'.put i v) T' (c.map (.put i v)) (r.put i v) := fun c r => .imp
    (List.mem_map_of_mem (f := fun e : K τ Ref × Ref => (e.1.map (Ref.put i v), e.2.put i v)))
    fun ⟨t, l, u, a, b, c⟩ => ⟨t, l, u, by rw [a, put_pl], b, by rw [c, put_w]⟩
  refine ⟨w.put (e1 ▸ hv), Finset.insert_subset_insert _ (e1 ▸ k.sub), fun c u g => Finset.mem_insert.2 ?_, p,
    fun n m => Finset.mem_insert_of_mem (k.lit n m), fun y my => (k.cov y my).imp_right fun ⟨r, g⟩ => ⟨_, Res.map (put_w i v)
      (fun c r g => (a c r g).elim (m c r) fun g => by simpa [g.1, Ref.put] using m _ _ g.2) y r g⟩, ?_, e4 ▸ k.z⟩
  · rcases g with g | g
    · obtain ⟨c, -, g | ⟨-, ⟨⟩⟩⟩ := put_mem g; exacts [(b _ _ (.inl g)).imp_right (k.val _ _), .inl rfl]
    · exact (b _ _ (.inr g)).imp_right (k.val _ _)
  · have := k.q; have := Finset.card_insert_le v sn; have := List.length_pos_of_mem hi
    simp only [St.put, e2, e3, List.length_erase_of_mem hi]; omega
theorem up_settle (f : Room Q Z D) {κ : St τ → O τ} (h : ∀ σ T sn, Kp D σ T sn Y → Closed σ → Upto N Q Z (κ σ) T) :
    ∀ (n : Nat) {σ T sn}, Kp D σ T sn Y → σ.tab.length ≤ n → Upto N Q Z (settle n σ κ) T
  | 0, σ, T, _, k, hn => h σ T _ k fun e he => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)] at he; cases he
  | n + 1, σ, T, sn, k, hn => by
    unfold settle
    cases hp : pick σ.tab with
    | none => exact h σ T _ k (pick_none _ hp)
    | some x =>
      obtain ⟨p, r, l⟩ := x
      obtain ⟨t, a, rfl, hm, ha, sub, hk, len, cs, f1, f2⟩ := k.wf.pick hp
      have nn : simT σ.prog T (.call t a) = none := by simp [simT, f1, f2]
      have u : ∀ v c s, SS σ T c s → Step l (update (simT σ.prog T) (.call t a) (some v)) c s ∨
          s = r ∧ Step l (update (simT σ.prog T) (.call t a) (some v)) c (.w v) := fun v c s g => g.elim
        (fun g => (cs _ g).symm.imp .inl fun e => by cases e; exact ⟨rfl, .inr ⟨t, a, v, rfl, update_self .., rfl⟩⟩)
        fun ⟨_, _, _, a, b, c⟩ => .inl (.inr ⟨_, _, _, a, upd_keep (.inl nn) b, c⟩)
      have d : ∀ v c x, Step l (update (simT σ.prog T) (.call t a) (some v)) c (.w x) → x = v ∨ SS σ T c (.w x) := by
        rintro v c x (g | ⟨_, _, _, a, b, ⟨⟩⟩); exact .inr (.inl (sub.subset g))
        rw [update_apply] at b; split at b; exacts [.inl (Option.some.inj b).symm, .inr (.inr ⟨_, _, _, a, b, rfl⟩)]
      cases r with
      | w v =>
        refine up_settle f h n (σ := { σ with tab := l, prog := update σ.prog (.call t a) (some v) }) ⟨k.wf.add ha sub hk rfl rfl rfl
          simT_P, k.sub, fun c x g => (d v c x (by rwa [SS, simT_P] at g)).elim (· ▸ k.val _ _ (.inl hm)) (k.val _ _), k.pts, k.lit, fun y m =>
          (k.cov y m).imp_right (.imp fun r => .mono fun c s g => ?_), k.q, k.z⟩ (by simp only; omega)
        rw [SS, simT_P]; exact (u v c s g).elim id fun g => g.1 ▸ g.2
      | s i =>
        refine ⟨(k.note f).1, (k.note f).2.1, ?_⟩
        simp only [LeakSimulator.H, f1, Upto, f2, St.flag]
        refine fun v _ => ⟨(k.note f).2.2, fun hv => up_settle f h n (k.put ((k.wf.ok _ hm).2 i rfl) (of_decide_eq_false hv)
          (k.wf.add (σ' := { σ with tab := l, pts := insert (.call t a) σ.pts }) ha sub hk rfl rfl rfl (simT_G f1)) rfl rfl rfl rfl
          (fun p n => ?_) (by simpa only [SS, simT_G f1] using u v) (by simpa only [SS, simT_G f1] using d v)) (by simp [St.put]; omega)⟩
        rw [update_apply] at n; split at n; exacts [Finset.mem_insert.2 (.inl ‹_›), Finset.mem_insert_of_mem (k.pts p n)]
theorem evIs_w (κ : List Ref → St τ → O τ) (σ) : ∀ a : List Nat, evIs (a.map .w) σ κ = κ (a.map .w) σ := fun a => by
  induction a generalizing κ with
  | nil => rfl
  | cons x a ih => simp only [List.map_cons, evIs, evI, ih]
theorem up_play (p : Play τ) : ∀ {D σ T sn Y}, Kp D σ T sn Y → Room Q Z D → Closed σ → Met Q Z p D → Upto N Q Z (ideal p σ) T := by
  have dr : ∀ (x : Tm τ) (κ : Nat → Play τ), (∀ v {D σ T sn Y}, Kp D σ T sn Y → Room Q Z D → Closed σ → Met Q Z (κ v) D →
      Upto N Q Z (ideal (κ v) σ) T) → ∀ {D σ T sn Y}, Kp D σ T sn Y → Closed σ → Met Q Z (.dec x κ) D →
      Upto N Q Z (ideal (.dec x κ) σ) T := fun x κ ih D σ T _ _ k cl ⟨X, s, f, m⟩ => by
    obtain ⟨_, _, k⟩ := k.grow X
    rw [ideal]
    refine up_ev f x k cl s fun r σ' T' ⟨⟨_, _, k'⟩, cl', _⟩ lv _ => ?_
    cases r with
    | w v => exact ih v k' f cl' (m v)
    | s i => exact ⟨(k'.note f).1, (k'.note f).2.1, fun v _ => ⟨(k'.note f).2.2, fun hv => up_settle f
        (fun _ _ _ k cl => ih v k f cl (m v)) _ (k'.put (lv i rfl) (of_decide_eq_false hv) (k'.wf.mono
          (σ' := { σ' with drawn := v :: σ'.drawn }) rfl rfl rfl rfl subset_rfl) rfl rfl rfl rfl k'.pts (fun _ _ => .inl)
          fun _ _ => .inr) (by simp [St.put])⟩⟩
  induction p with
  | ret => exact fun k f _ _ => ⟨(k.note f).1, (k.note f).2.1, trivial⟩
  | ask t a κ ih =>
    intro D σ T _ _ k _ cl m
    have := dr (.h t (a.map .w)) κ ih k cl m
    rw [ideal, evI, evIs_w, node] at this; rw [ideal]
    simpa only [show (K.call t (a.map Ref.w)).plain = _ from plain_call t a, K.args, List.filterMap_map, Function.comp_def,
      Ref.word, List.filterMap_some] using this
  | shw x κ ih =>
    intro D σ T _ _ k _ cl m
    rw [show ideal (.shw x κ) σ = ideal (.dec x κ) σ by rw [ideal, ideal]; congr 1]; exact dr x κ ih k cl m
  | dec x κ ih => exact fun k _ => dr x κ ih k
  | test x y κ ih =>
    rintro D σ T _ _ k - cl ⟨X, s, f, m⟩
    obtain ⟨_, _, k⟩ := k.grow X
    rw [ideal]
    exact up_ev f x k cl (List.append_subset.1 s).1 fun r σ' T' ⟨⟨_, _, k'⟩, cl', _⟩ _ g => up_ev f y k' cl'
      (List.append_subset.1 s).2 fun r' σ2 T2 ⟨⟨_, _, k2⟩, cl2, _, u⟩ _ g' => ih _ (k2.see (ress_word k2 [x, y] [r, r']
        (by simpa [Tm.partss] using s) ⟨_, _, rfl, g.mono u, _, _, rfl, g', rfl⟩)) f cl2 (m _)
/-- **Q exceeds the number of distinct words and subterms of a run, Z bounds those that hold a seed or coin** -/
theorem met_upto (p : Play τ) (hQ : 0 < Q) (m : Met Q Z p []) : Upto N Q Z (ideal p .init) fun _ => none :=
  up_play p (sn := {0}) (Y := []) ⟨wf_init, subset_rfl, by rintro _ _ (⟨⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩, _⟩), fun _ n => absurd rfl n,
    fun _ m => absurd m List.not_mem_nil, nofun, le_rfl, le_rfl⟩
    ⟨hQ, Nat.zero_le _⟩ nofun m
#print axioms met_upto
end Hide
