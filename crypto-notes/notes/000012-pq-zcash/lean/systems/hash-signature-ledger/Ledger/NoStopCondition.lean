import Ledger.DatabaseDiscipline
import Ledger.SideMatchingRules
/-! The first game does not stop if no handle opens and no two nodes become one. -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {H : Hash Nat}
local notation "ω" => om H fun _ => 0
def T1.Go : T1 → Prop | .val _ s k => ∀ v ∉ s, (k v).Go | .neq _ _ k => k.Go | .stop => False | _ => True
/-- Z bounds the terms met and the atoms on every run -/
def T1.Cap (Z : Nat) : T1 → List T → Prop
  | .val x s k, X => Fits Z (meet X (subs x)) ∧ ∀ v ∉ s, (k v).Cap Z (meet X (subs x))
  | .neq x y k, X => Fits Z (meet X (subss [x, y])) ∧ k.Cap Z (meet X (subss [x, y])) | _, _ => True
theorem stops_zero {N Z} (hN : 0 < N) (t : T1) : ∀ X, t.Go → t.Cap Z X → (t.named Z X).stops N = 0 := by
  induction t with
  | val x s k ih =>
    intro X g c; simp only [T1.named, c.1, ite_true, G1.stops]
    exact (avg_congr fun v _ => by split; rfl; exact ih v _ (g v ‹_›) (c.2 v ‹_›)).trans (avg_const hN 0)
  | neq x y k ih => intro X g c; simp only [T1.named, c.1, ite_true, G1.stops]; exact ih _ g c.2
  | stop => exact fun _ g => g.elim
  | _ => intros; rfl
/-- a reading of Leak in which the drawn terms are among S and all of S is known -/
def Rds (S : List T) (n : T → T) : Prop := ∃ w L an, Fix w L an n ∧ (∀ e ∈ L, e.1 ∈ S) ∧ ∀ s ∈ S, (n s).IsW
/-- known once x is -/
inductive OpnX (n : T → T) (x : T) : T → Prop
  | kn {u} : (n u).IsW → OpnX n x u | eq {u} : n u = n x → OpnX n x u | h t a : (∀ u ∈ a, OpnX n x u) → OpnX n x (.h t a)
def SubE (E : List T) (y : T) : Prop := ∃ x ∈ E, Sub y x
def Stay (S E : List T) (x : T) : Prop := ∀ n, Rds S n → Sec n x →
  (∀ t a, .h t a ∈ E → Opened n (.h t a) ∨ ∃ u ∈ a, ¬ OpnX n x u) ∧ ∀ t a, SubE E (.h t a) →
    (∀ u ∈ a, OpnX n x u → (n u).IsW ∨ n u = n x) ∨ (∀ u ∈ a, OpnX n x u) ∨
    ∃ θ l, a = θ :: l ∧ ¬ OpnX n x θ ∧ ∀ θ' l', SubE E (.h t (θ' :: l')) → n θ' = n θ → θ' :: l' = a
/-- S: terms shown; E: terms evaluated -/
def NO : Play Tag → List T → List T → Prop
  | .ret _, _, _ => True | .ask _ _ k, S, E => ∀ v, NO (k v) S E
  | .test x y k, S, E => ∀ b, NO (k b) S (x :: y :: E)
  | .shw x k, S, E | .dec x k, S, E => ((∀ n, Rds S n → (n x).IsW) ∧ ∀ v, NO (k v) S (x :: E)) ∨
      Stay S (x :: E) x ∧ ∀ v, NO (k v) (x :: S) (x :: E)
noncomputable def lf (t : T1) : O Tag := .ret (decide (¬ t.Go))
theorem lf_iff {t : T1} {G} : prg 1 true (lf t) G ≤ 0 ↔ t.Go := by
  by_cases c : t.Go <;> simp [lf, prg, c]
theorem go_look' {σ : St Tag} {p} {kt : Nat → St Tag → T1} (g : prg 1 true (σ.look p fun v σ => lf (kt v σ)) (Tω ω) ≤ 0) :
    (look1 H σ p kt).Go := by
  rw [St.look, simH] at g; unfold look1; split
  · trivial
  · rename_i c; simp only [St.flag, prg, c, decide_false] at g; exact (lf_iff (G := Tω ω)).1 g
def Org (H : Hash Nat) (σ : St Tag) (F : T → Prop) : Prop := (∀ p, σ.prog p = none) ∧ ∀ e ∈ σ.tab, ∃ y, F y ∧ KeyR (SI (om H fun _ => 0) σ) y e.1
variable {L : List (T × Nat)} {an : List Nat} {F : T → Prop}
theorem go_look {σ : St Tag} (i : IV ω σ L an) (cl : Closed σ) {t a} (ha : ∀ n ∈ a, n ∈ σ.seen) {k : Nat → St Tag → T1}
    (h : ∀ v σ', IV ω σ' L an → Closed σ' → ExtInv ω σ σ' → σ'.tab = σ.tab ∧ σ'.prog = σ.prog → (k v σ').Go) : (look1 H σ (.call t a) k).Go := by
  have : look1 H σ (.call t a) k = look1 H σ (.call t a) fun v σ' => if σ'.tab = σ.tab ∧ σ'.prog = σ.prog then k v σ' else .ret true := by
    simp [look1, St.got]
  rw [this]
  refine go_look' (ue_look le_rfl i cl ha fun v σ' a b c _ => lf_iff.2 ?_)
  split; exact h v σ' a.drop b c ‹_›; trivial
theorem go_node {σ : St Tag} (w : IV ω σ L an) (cl : Closed σ) {c : K Tag Ref} (hc : ∀ r ∈ c.args, Live σ r) {k : Ref → St Tag → T1}
    (h : ∀ r σ', IV ω σ' L an → Closed σ' → ExtInv ω σ σ' → Live σ' r → SI ω σ' c r → (σ'.prog = σ.prog ∧ ∀ e ∈ σ'.tab, e.1 = c ∨ e ∈ σ.tab) →
      (k r σ').Go) : (node1 H c σ k).Go := by
  have g := ue_node (N := 1) (b := true) le_rfl w cl hc
    (k := fun r σ' => lf (if σ'.prog = σ.prog ∧ ∀ e ∈ σ'.tab, e.1 = c ∨ e ∈ σ.tab then k r σ' else .ret true)) fun r σ' a b c d e => lf_iff.2 (by
      split; exact h r σ' a b c d e ‹_›; trivial)
  unfold node at g; unfold node1
  have e : (σ.see (c.args.filterMap Ref.word)).tab = σ.tab := rfl
  have e2 : (σ.see (c.args.filterMap Ref.word)).prog = σ.prog := rfl
  generalize σ.see (c.args.filterMap Ref.word) = ρ at *
  cases hp : c.plain with
  | some p =>
    simp only [hp] at g
    have := go_look' g
    unfold look1 at this ⊢; dsimp only; split
    · trivial
    · rename_i q; rw [if_neg q] at this; dsimp only at this; rwa [if_pos] at this; exact ⟨e2, fun _ m => .inr (e ▸ m)⟩
  | none =>
    simp only [hp] at g; dsimp only
    cases hl : ρ.tab.lookup c <;> simp only [hl] at g ⊢ <;> rw [lf_iff, if_pos] at g
    exacts [g, ⟨e2, List.forall_mem_cons.2 ⟨.inl rfl, fun _ m => .inr (e ▸ m)⟩⟩, g, ⟨e2, fun _ m => .inr (e ▸ m)⟩]
theorem Org.ext {σ σ' : St Tag} (o : Org H σ F) (x : ExtInv ω σ σ') {y c} (f : F y) (k : KeyR (SI ω σ) y c)
    (t : σ'.prog = σ.prog ∧ ∀ e ∈ σ'.tab, e.1 = c ∨ e ∈ σ.tab) : Org H σ' F := ⟨t.1 ▸ o.1, fun e m =>
  (t.2 e m).elim (fun q => ⟨y, f, q ▸ k.mono x.2.1⟩) fun m => let ⟨y, f, k⟩ := o.2 e m; ⟨y, f, k.mono x.2.1⟩⟩
mutual
theorem go_ev : ∀ (x : T) {σ : St Tag} (_ : IV ω σ L an) (_ : Closed σ) (_ : Org H σ F) (_ : ∀ y, Sub y x → F y) {k : Ref → St Tag → T1}
    (_ : ∀ r σ', IV ω σ' L an → Closed σ' → Org H σ' F → ExtInv ω σ σ' → Live σ' r → Res (SI ω σ') x r → (k r σ').Go), (ev1 H x σ k).Go
  | .w n, σ, w, cl, o, _, k, h => h (.w n) σ w cl o .rfl (by rintro i ⟨⟩) rfl
  | .atom i, σ, w, cl, o, f, k, h => go_node w cl (c := .atom i) (by simp [K.args])
      fun r σ' a b c d e t => h r σ' a b (o.ext c (f _ (.refl _)) rfl t) c d e
  | .h t a, σ, w, cl, o, f, k, h => by
    simp only [ev1]
    exact go_evs a w cl o (fun x m y s => f y (.arg m s)) fun rs σ' w' cl' o' ex lv g => go_node w' cl' (c := .call t rs) lv
      fun r σ2 w2 cl2 ex2 l2 s q => h r σ2 w2 cl2 (o'.ext ex2 (f _ (.refl _)) ⟨rs, g, rfl⟩ q) (ex.trans ex2) l2 ⟨rs, g.mono ex2.2.1, s⟩
theorem go_evs : ∀ (a : List T) {σ : St Tag} (_ : IV ω σ L an) (_ : Closed σ) (_ : Org H σ F) (_ : ∀ x ∈ a, ∀ y, Sub y x → F y)
    {k : List Ref → St Tag → T1} (_ : ∀ rs σ', IV ω σ' L an → Closed σ' → Org H σ' F → ExtInv ω σ σ' → (∀ r ∈ rs, Live σ' r) →
      Ress (SI ω σ') a rs → (k rs σ').Go), (evs1 H a σ k).Go
  | [], σ, w, cl, o, _, k, h => h [] σ w cl o .rfl (by simp) rfl
  | x :: a, σ, w, cl, o, f, k, h => by
    simp only [evs1]
    refine go_ev x w cl o (f x (.head _)) fun r σ' w' cl' o' ex lv g => go_evs a w' cl' o' (fun x m => f x (.tail _ m))
      fun rs σ2 w2 cl2 o2 ex2 lv2 g2 => h (r :: rs) σ2 w2 cl2 o2 (ex.trans ex2) (fun y hy => ?_) ⟨r, rs, rfl, g.mono ex2.2.1, g2⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exact lv.ext ex2.1; exact lv2 y hy
end
theorem ress_mem {S : Rel Tag} : ∀ {a : List T} {rs}, Ress S a rs → (∀ u ∈ a, ∃ r ∈ rs, Res S u r) ∧ ∀ r ∈ rs, ∃ u ∈ a, Res S u r
  | [], _, g => by cases g; simp
  | x :: a, _, ⟨r, rs, rfl, g1, g2⟩ =>
    ⟨List.forall_mem_cons.2 ⟨⟨r, .head _, g1⟩, fun u m => let ⟨r, m, g⟩ := (ress_mem g2).1 u m; ⟨r, .tail _ m, g⟩⟩,
     List.forall_mem_cons.2 ⟨⟨x, .head _, g1⟩, fun u m => let ⟨r, m, g⟩ := (ress_mem g2).2 u m; ⟨r, .tail _ m, g⟩⟩⟩
structure JV (H : Hash Nat) (σ : St Tag) (L : List (T × Nat)) (an : List Nat) (S E : List T) : Prop where
  iv : IV (om H fun _ => 0) σ L an
  cl : Closed σ
  org : Org H σ (SubE E)
  sub : ∀ e ∈ L, e.1 ∈ S ∧ e.1 ∈ E
  kn : ∀ s ∈ S, ∃ v, Res (SI (om H fun _ => 0) σ) s (.w v)
theorem JV.rds {σ S E} (j : JV H σ L an S E) : Rds S (nOf (ST ω σ)) :=
  ⟨_, L, an, j.iv.fix j.cl, fun e m => (j.sub e m).1, fun s m => let ⟨v, g⟩ := j.kn s m; by rw [(n_w (j.iv.func j.cl)).2 (g.mono (si_st _))]; trivial⟩
theorem JV.ev {σ S E E'} (j : JV H σ L an S E) (x : T) (s : E ⊆ E') (m : x ∈ E') {k : Ref → St Tag → T1}
    (h : ∀ r σ', JV H σ' L an S E' → Res (SI ω σ') x r → (k r σ').Go) : (ev1 H x σ k).Go :=
  go_ev (F := SubE E') x j.iv j.cl ⟨j.org.1, fun e g => let ⟨y, ⟨z, a, b⟩, c⟩ := j.org.2 e g; ⟨y, ⟨z, s a, b⟩, c⟩⟩ (fun _ g => ⟨x, m, g⟩)
    fun r σ' a b c d _ g => h r σ' ⟨a, b, c, fun e m => (j.sub e m).imp_right (s ·), fun s m => (j.kn s m).imp fun _ g => g.mono d.2.1⟩ g
theorem not_plain {t} {rs : List Ref} {p : K Tag Nat} {l} (m : .s l ∈ rs) : K.call t rs ≠ p.map .w := fun e => by
  have := congrArg K.args e; rw [K.args_map] at this
  obtain ⟨_, _, q⟩ := List.mem_map.1 (this ▸ m : Ref.s l ∈ p.args.map Ref.w); cases q
theorem all_w {t : Tag} {rs : List Ref} (h : (K.call t rs).plain = none) : ∃ l, .s l ∈ rs := by
  simp only [K.plain, ite_eq_right_iff, reduceCtorEq, imp_false, not_forall] at h
  obtain ⟨r, m, q⟩ := h; cases r; exact absurd rfl q; exact ⟨_, m⟩
theorem JV.draw {σ S E x i v} (j : JV H σ L an S E) (xe : x ∈ E) (g : Res (SI ω σ) x (.s i)) (hv : v ∉ σ.seen) (st : Stay S E x)
    {k : St Tag → T1} (h : ∀ σ', JV H σ' ((x, v) :: L) an (x :: S) E → (k σ').Go) :
    (settle1 H σ.tab.length ({ σ with drawn := v :: σ.drawn }.put i v) k).Go := by
  have fu := j.iv.func j.cl; have uq := j.iv.uniq
  have gx := g.mono (si_st _)
  obtain ⟨s1, s2⟩ := st _ j.rds (sec_nw fu gx)
  generalize hn : nOf (ST ω σ) = n at s1 s2
  have kw : ∀ {u r}, Res (SI ω σ) u r → ((n u).IsW ↔ ∃ w, r = .w w) ∧ (n u = n x ↔ r = .s i) := fun {u r} q => by
    have q := q.mono (si_st _); subst hn
    refine ⟨?_, fun e => Res.func fu _ _ _ (k1 fu _ _ _ e q) gx, fun e => k2 fu uq _ _ _ q (e ▸ gx)⟩
    cases r with
    | w w => rw [(n_w fu).2 q]; exact ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
    | s l => exact ⟨fun o => absurd o (sec_nw fu q), nofun⟩
  have sec : ∀ {u r}, Res (SI ω σ) u r → ¬ OpnX n x u → ∃ l, r = .s l := fun {u r} q o => by
    cases r; exact absurd (.kn ((kw q).1.2 ⟨_, rfl⟩)) o; exact ⟨_, rfl⟩
  let J := fun σ' : St Tag => σ'.prog = σ.prog ∧ ∃ f : Ref → Ref, (∀ w, f (.w w) = .w w) ∧ f (.s i) = .w v ∧
    (∀ r l, f r = .s l → r = .s l) ∧ (∀ u l, Res (SI ω σ) u (.s l) → ¬ OpnX n x u → f (.s l) = .s l) ∧
    (∀ c r, SI ω σ c r → SI ω σ' (c.map f) (f r)) ∧ ∃ l0 : List (K Tag Ref × Ref), l0.Sublist σ.tab ∧ σ'.tab = l0.map (fun e => (e.1.map f, f e.2)) ∧
    ∀ e ∈ l0, f e.2 = e.2 ∨ e.2 = .s i
  have shut : ∀ {f : Ref → Ref} {t a rs} {p : K Tag Nat}, (∀ u l, Res (SI ω σ) u (.s l) → ¬ OpnX n x u → f (.s l) = .s l) → Ress (SI ω σ) a rs →
      (∃ u ∈ a, ¬ OpnX n x u) → (K.call t rs).map f ≠ p.map .w := fun {f t a rs p} hf k ⟨u, m, o⟩ => by
    obtain ⟨r, mr, q⟩ := (ress_mem k).1 u m
    obtain ⟨l, rfl⟩ := sec q o
    exact not_plain (l := l) (hf u l q o ▸ List.mem_map_of_mem mr)
  have pt : ∀ {a b r l}, Ref.put a b r = .s l → r = .s l ∧ l ≠ a := fun q => by
    unfold Ref.put at q; split at q; cases q; subst q; exact ⟨rfl, by rintro rfl; contradiction⟩
  have tb : ∀ {c l}, SI ω σ c (.s l) → (c, .s l) ∈ σ.tab := by rintro c l (q | ⟨_, _, _, _, _, ⟨⟩⟩); exact q
  refine p_settle' (Φ := T1.Go) J ?_ (.inr ?_) ?_ _ _ (ivm (j.iv.draw g hv)) ?_ (by simp [St.put])
  · rintro σ' p i' l w ⟨e, f, f1, f2, f3, f4, f5, l0, sb, e0, f6⟩ hp np
    obtain ⟨-, -, sl, hm, ⟨t, a, rfl⟩, m, no⟩ := w.step hp np
    generalize hu : ans H σ' (.call t a) = u at m
    rw [e0] at sl hm
    obtain ⟨l1, s1, rfl⟩ := List.sublist_map_iff.1 sl
    obtain ⟨⟨c0, r0⟩, m0, q0⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at q0
    cases f3 _ _ q0.2
    refine ⟨e, Ref.put i' u ∘ f, fun w => by simp [f1, put_w], by simp [f2, put_w], fun r l q => f3 _ _ (pt q).1, fun y l q o => ?_,
      fun c r q => K.map_map .. ▸ m _ _ (f5 c r q), l1, s1.trans sb, by simp only [opn1, St.put, hu, List.map_map, Function.comp_def, K.map_map],
      fun z mz => (f6 z (s1.subset mz)).imp_left fun q => ?_⟩
    · have : l ≠ i' := by
        rintro rfl
        obtain ⟨c, kc, sc⟩ := q.key
        cases j.iv.uq _ _ _ (tb sc) (sb.subset m0)
        cases y with
        | w => exact kc
        | atom => cases kc; cases q0.1
        | h t' a' =>
          obtain ⟨rs, kr, rfl⟩ := kc
          exact shut f4 kr (by by_contra c; exact o (.h _ _ fun u m => by_contra fun d => c ⟨u, m, d⟩)) q0.1
      simp [f4 y l q o, Ref.put, this]
    · have := no _ (List.mem_map_of_mem mz)
      simp only [Function.comp, Ref.put]; rw [if_neg this, q]
  · rintro σ' w ⟨e, f, f1, f2, f3, f4, f5, l0, sb, e0, f6⟩
    refine ⟨e ▸ j.org.1, fun p u l hp => ?_, fun cl => ?_⟩
    · obtain ⟨l1, l2, c, e1, -, hc⟩ := pick_some _ hp
      obtain ⟨rfl, t, a, rfl⟩ := plain_some hc
      obtain ⟨⟨c0, r0⟩, m0, q0⟩ := List.mem_map.1 (show (_, Ref.w u) ∈ l0.map _ from e0 ▸ e1 ▸ List.mem_append_right _ (.head _))
      simp only [Prod.mk.injEq] at q0
      obtain ⟨y, ye, ky⟩ : ∃ y ∈ E, KeyR (SI ω σ) y c0 := by
        rcases f6 _ m0 with q | q
        · cases q.symm.trans q0.2
          obtain ⟨z, mz, kz, -⟩ := j.iv.l2 c0 u (.inl (sb.subset m0)); exact ⟨_, (j.sub z mz).2, kz⟩
        · cases q
          obtain ⟨c, kc, sc⟩ := g.key
          cases j.iv.uq _ _ _ (tb sc) (sb.subset m0); exact ⟨x, xe, kc⟩
      cases y with
      | w => exact ky
      | atom => cases ky; cases q0.1
      | h t' a' =>
        obtain ⟨rs, kr, rfl⟩ := ky
        refine shut f4 kr ((s1 _ _ ye).resolve_left fun o => ?_) q0.1
        obtain ⟨l, ml⟩ := all_w (j.cl _ (sb.subset m0))
        obtain ⟨u, mu, q⟩ := (ress_mem kr).2 _ ml
        obtain ⟨_, ⟨⟩⟩ := (kw q).1.1 (o u mu)
    · have op : ∀ u, OpnX n x u → ∀ r, Res (SI ω σ) u r → ∀ l, f r ≠ .s l := by
        intro u o; induction o with
        | kn o => intro r q l; obtain ⟨w, rfl⟩ := (kw q).1.1 o; simp [f1]
        | eq o => intro r q l; rw [(kw q).2.1 o, f2]; simp
        | h t a _ ih =>
          rintro r ⟨rs, kr, q⟩ l c
          rcases f5 _ _ q with q | ⟨_, _, _, _, _, q⟩
          · obtain ⟨l', ml⟩ := all_w (cl _ q)
            obtain ⟨r', mr, c'⟩ := List.mem_map.1 ml
            obtain ⟨u, mu, q'⟩ := (ress_mem kr).2 _ mr
            exact ih u mu _ q' _ c'
          · rw [c] at q; cases q
      have one : ∀ e ∈ l0, e.1.map f = e.1.map (Ref.put i v) ∨ ∀ e' ∈ l0, e'.1.map f = e.1.map f → e'.1 = e.1 := by
        intro e m
        obtain ⟨y, sy, ky⟩ := j.org.2 e (sb.subset m)
        cases y with
        | w => exact ky.elim
        | atom => rw [show e.1 = _ from ky]; exact .inl rfl
        | h t a =>
          obtain ⟨rs, kr, q⟩ := ky
          rcases s2 t a sy with c | c | ⟨θ, l, rfl, o, c⟩
          · refine .inl (K.map_congr _ fun r mr => ?_)
            obtain ⟨u, mu, qu⟩ := (ress_mem kr).2 r (by rwa [q] at mr)
            by_cases o : OpnX n x u
            · rcases c u mu o with c | c
              · obtain ⟨w, rfl⟩ := (kw qu).1.1 c; rw [f1, put_w]
              · rw [(kw qu).2.1 c, f2]; simp [Ref.put]
            · obtain ⟨l, rfl⟩ := sec qu o
              rw [f4 u l qu o, Ref.put, if_neg fun d => o (.eq ((kw qu).2.2 d))]
          · have := cl _ (e0 ▸ List.mem_map_of_mem m)
            rw [q] at this
            obtain ⟨l', ml⟩ := all_w this
            obtain ⟨r', mr, c'⟩ := List.mem_map.1 ml
            obtain ⟨u, mu, q'⟩ := (ress_mem kr).2 _ mr
            exact absurd c' (op u (c u mu) _ q' _)
          · refine .inr fun e' m' d => ?_
            obtain ⟨y, sy', ky⟩ := j.org.2 e' (sb.subset m')
            have ⟨r, rs1, er, qθ, _⟩ := kr
            obtain ⟨z, rfl⟩ := sec qθ o
            rw [q, er] at d
            cases y with
            | w => exact ky.elim
            | atom => rw [show e'.1 = _ from ky] at d; cases d
            | h t' a' =>
              obtain ⟨rs', kr', q'⟩ := ky
              rw [q'] at d; simp only [K.map, K.call.injEq, List.map_cons, f4 θ z qθ o] at d
              obtain ⟨rfl, d⟩ := d
              cases a' with
              | nil => cases kr'; cases d
              | cons θ' l' =>
                have ⟨r', _, er', qθ', _⟩ := kr'
                rw [er'] at d; cases f3 _ _ (List.cons.inj d).1
                rw [c θ' l' sy' (hn ▸ k2 fu uq _ _ _ (qθ'.mono (si_st _)) (qθ.mono (si_st _)))] at kr'
                rw [q, q', Ress.func fu _ _ _ (kr.mono (si_st _)) (kr'.mono (si_st _))]
      rw [e0, List.map_map]
      refine List.pairwise_map.2 (((List.pairwise_map.1 j.iv.wf.nd).sublist sb).imp_of_mem fun {a b} ma mb ne d => ne ?_)
      rcases one a ma with c | c
      · rcases one b mb with c' | c'
        · exact K.map_inj _ _ (fun r hr r' hr' => put_inj hv ((j.iv.wf.ok a (sb.subset ma)).1 r hr)
            ((j.iv.wf.ok b (sb.subset mb)).1 r' hr')) (c.symm.trans ((show a.1.map f = b.1.map f from d).trans c'))
        · exact c' a ma d
      · exact (c b mb (show a.1.map f = b.1.map f from d).symm).symm
  · rintro σ' w cl ⟨e, f, f1, f2, -, -, f5, l0, sb, e0, -⟩
    refine h σ' ⟨w, cl, ⟨e ▸ j.org.1, fun z mz => ?_⟩, List.forall_mem_cons.2 ⟨⟨.head _, xe⟩, fun e m => (j.sub e m).imp_left (.tail _)⟩,
      List.forall_mem_cons.2 ⟨⟨v, f2 ▸ Res.map f1 f5 _ _ g⟩, fun s q => (j.kn s q).imp fun u g => f1 u ▸ Res.map f1 f5 _ _ g⟩⟩
    obtain ⟨z0, m0, rfl⟩ := List.mem_map.1 (e0 ▸ mz)
    obtain ⟨y, a, k⟩ := j.org.2 z0 (sb.subset m0)
    exact ⟨y, a, k.map f1 f5⟩
  · refine ⟨rfl, Ref.put i v, put_w i v, by simp [Ref.put], fun _ _ q => (pt q).1,
      fun u l q o => if_neg fun d => o (.eq ((kw q).2.2 d)), ?_, σ.tab, .refl _, rfl, fun e _ => (Classical.em (e.2 = Ref.s i)).symm.imp_left fun q => if_neg q⟩
    rintro c r (g | ⟨t', vs, v', rfl, g, rfl⟩)
    · exact .inl (List.mem_map.2 ⟨_, g, rfl⟩)
    · exact .inr ⟨t', vs, v', put_pl .., g, put_w ..⟩
theorem go_ties {x D} {k : List T → T1} (g : ∀ D, (k D).Go) : (ties1 x D k).Go := by
  have c : ∀ u u' (k : T1), k.Go → (cmp1 u u' k).Go := fun u u' k g => by unfold cmp1; split_ifs <;> exact g
  unfold ties1; split
  · split
    · exact g _
    · rename_i u _ _
      have : ∀ l : List T, (l.foldr (cmp1 u) (k (u :: D))).Go := fun l => by
        induction l with | nil => exact g _ | cons _ _ ih => exact c _ _ _ ih
      exact this D
  · exact g _
theorem go_play (p : Play Tag) : ∀ σ L an D S E, JV H σ L an S E → NO p S E → (gameOne H p σ L D).Go := by
  induction p with
  | ret => intros; trivial
  | ask t a k ih =>
    intro σ L an D S E j no
    exact go_look (σ := σ.see a) (j.iv.see a) j.cl (fun n hn => Finset.mem_union_right _ (by simpa using hn))
      fun v σ' w cl ex e => ih v σ' L an D S E ⟨w, cl, ⟨e.2 ▸ j.org.1, fun z m => let ⟨y, f, k⟩ := j.org.2 z (by rwa [e.1] at m); ⟨y, f, k.mono ex.2.1⟩⟩,
        j.sub, fun s m => (j.kn s m).imp fun _ g => g.mono ex.2.1⟩ (no v)
  | test x y k ih =>
    intro σ L an D S E j no; rw [gameOne]
    refine j.ev (E' := x :: y :: E) x (fun _ m => .tail _ (.tail _ m)) (.head _) fun r σ1 j _ =>
      j.ev y (fun _ m => m) (.tail _ (.head _)) fun r' σ2 j _ => ?_
    have := fun D => ih (decide (r = r')) (σ2.see ([r, r'].filterMap Ref.word)) L an D S _ ⟨j.iv.see _, j.cl, j.org, j.sub, j.kn⟩ (no _)
    dsimp only; split
    · exact this D
    · exact go_ties fun D => go_ties fun D => by unfold cmp1; split_ifs <;> exact this D
  | shw x k ih | dec x k ih =>
    intro σ L an D S E j no; rw [gameOne]
    refine j.ev (E' := x :: E) x (fun _ => .tail _) (.head _) fun r σ1 j g => ?_
    cases r with
    | w v =>
      rcases no with no | no
      · exact ih v _ _ _ _ _ _ j (no.2 v)
      · exact ih v _ _ _ _ _ _ ⟨j.iv, j.cl, j.org, fun e m => (j.sub e m).imp_left (.tail _), List.forall_mem_cons.2 ⟨⟨v, g⟩, j.kn⟩⟩ (no.2 v)
    | s i =>
      rcases no with no | no
      · exact absurd (no.1 _ j.rds) (sec_nw (j.iv.func j.cl) (g.mono (si_st _)))
      · exact go_ties fun D v hv => j.draw (.head _) g hv no.1 fun σ2 j2 => ih v _ _ _ D _ _ j2 (no.2 v)
theorem no_go (H : Hash Nat) (p : Play Tag) (h : NO p [] []) : (gameOne H p .init [] []).Go :=
  go_play p _ _ [] _ _ _ ⟨iv_init, by simp [Closed, St.init], by simp [Org, St.init], by simp, by simp⟩ h
end PrunedLedger
