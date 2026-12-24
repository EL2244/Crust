import InBandCounted.TermsCountOnce
/-! Costs of plays: p public words and nodes, z others; sizes of the books -/
namespace PrivacyGame
open PrunedLedger Hide
theorem fm_len {α β} {f : α → List β} {c} : ∀ (l : List α) {n}, l.length ≤ n → (∀ a ∈ l, (f a).length ≤ c) → (l.flatMap f).length ≤ n * c
  | [], _, _, _ => Nat.zero_le _
  | a :: l, n + 1, ln, h => by
    have := fm_len l (n := n) (by simpa using ln) fun b m => h b (.tail _ m); have := h a (.head _)
    rw [List.flatMap_cons, List.length_append, Nat.succ_mul]; omega
variable {Pm Z p z c : Nat} {D : List T}
def Sz (D : List T) (p z : Nat) : Prop := D.length ≤ p + z ∧ D.countP (·.hid) ≤ z
theorem Sz.le {p' z'} (h : Sz D p z) (a : p ≤ p') (b : z ≤ z') : Sz D p' z' := ⟨by have := h.1; omega, h.2.trans b⟩
local notation "MT" => Met (Pm + Z + 1) Z
theorem met_grow {X} : ∀ {g : Play Tag}, MT g (X ++ D) → MT g D
  | .ret _, h => h
  | .ask .., ⟨Y, h⟩ | .shw .., ⟨Y, h⟩ | .dec .., ⟨Y, h⟩ | .test .., ⟨Y, h⟩ => ⟨Y ++ X, by rwa [List.append_assoc]⟩
def In (D : List T) (x : T) : Prop := x.parts ⊆ D
theorem In.mono {D' x} (h : In D x) (s : D ⊆ D') : In D' x := List.Subset.trans h s
theorem in_h {t a} (h : In D (.h t a)) : ∀ y ∈ a, In D y := by
  have : ∀ a : List T, ∀ y ∈ a, y.parts ⊆ Tm.partss a := fun a => by
    induction a with
    | nil => nofun
    | cons x a ih => exact List.forall_mem_cons.2 ⟨List.subset_append_left .., fun y m => List.subset_append_of_subset_right _ (ih y m)⟩
  exact fun y m _ g => h (.tail _ (this a y m g))
/-- the terms l need at most c new members -/
def Rq (D : List T) (l : List T) (c : Nat) : Prop := ∃ X, (∀ x ∈ l, In (X ++ D) x) ∧ X.length ≤ c
theorem Rq.le {l c'} (h : Rq D l c) (a : c ≤ c') : Rq D l c' := h.imp fun _ g => ⟨g.1, g.2.trans a⟩
theorem Rq.of {l} (h : ∀ x ∈ l, In D x) : Rq D l 0 := ⟨[], h, le_rfl⟩
theorem In.rq {x} (h : In D x) : Rq D [x] 0 := .of (List.forall_mem_singleton.2 h)
theorem Rq.app {a b d} : Rq D a c → Rq D b d → Rq D (a ++ b) (c + d) := fun ⟨X, g, l⟩ ⟨Y, g', l'⟩ =>
  ⟨X ++ Y, List.forall_mem_append.2 ⟨fun x m => (g x m).mono (by simp), fun x m => (g' x m).mono (by simp)⟩, by simp; omega⟩
theorem Rq.cons {x a d} : Rq D [x] c → Rq D a d → Rq D (x :: a) (c + d) := .app
theorem Rq.sz (x : T) (h : x.parts.length ≤ c) : Rq D [x] c := ⟨x.parts, List.forall_mem_singleton.2 (List.subset_append_left ..), h⟩
theorem Rq.w {n} : Rq D [.w n] 1 := .sz _ le_rfl
theorem partss_sub : ∀ {a : List T}, (∀ x ∈ a, In D x) → Tm.partss a ⊆ D
  | [], _ => List.nil_subset _
  | x :: _, g => List.append_subset.2 ⟨g x (.head _), partss_sub fun y m => g y (.tail _ m)⟩
theorem Rq.h {t a} : Rq D a c → Rq D [.h t a] (c + 1) := fun ⟨X, g, l⟩ =>
  ⟨.h t a :: X, List.forall_mem_singleton.2 (List.cons_subset_cons _ (partss_sub g)), Nat.succ_le_succ l⟩
theorem Rq.nil : Rq D [] 0 := .of fun _ m => nomatch m
theorem tr {a b c : List T} (h : a ⊆ b) (g : b ⊆ c) : a ⊆ c := List.Subset.trans h g
theorem Rq.flat {α} {f : α → List T} : ∀ (l : List α) {n}, l.length ≤ n → (∀ a ∈ l, Rq D (f a) c) → Rq D (l.flatMap f) (n * c)
  | [], _, _, _ => Rq.nil.le (Nat.zero_le _)
  | a :: l, n + 1, ln, h => ((h a (.head _)).app (Rq.flat l (n := n) (by simpa using ln) fun b m => h b (.tail _ m))).le
      (by rw [Nat.succ_mul]; omega)
theorem Rq.map {α n} {f : α → T} (l : List α) (ln : l.length ≤ n) (h : ∀ a ∈ l, Rq D [f a] c) : Rq D (l.map f) (n * c) :=
  List.map_eq_flatMap ▸ .flat l ln h
theorem Rq.ws {n} (l : List Nat) (ln : l.length ≤ n) : Rq D (l.map .w) n := (Rq.map l ln fun _ _ => .w).le (by omega)
theorem Rq.next {a b d} : Rq D a c → (∀ D', D ⊆ D' → (∀ x ∈ a, In D' x) → Rq D' b d) → Rq D b (c + d) := fun ⟨X, g, l⟩ h =>
  let ⟨Y, g', l'⟩ := h _ (List.subset_append_right X D) g; ⟨Y ++ X, by rwa [List.append_assoc], by simp; omega⟩
mutual
theorem pub_parts : ∀ x : T, x.hid = false → ∀ y ∈ x.parts, y.hid = false
  | .w _, h => List.forall_mem_singleton.2 h
  | .h _ a, h => List.forall_mem_cons.2 ⟨h, pub_partss a h⟩
theorem pub_partss : ∀ a : List T, Tm.hids a = false → ∀ y ∈ Tm.partss a, y.hid = false
  | [], _ => nofun
  | x :: a, h => List.forall_mem_append.2 ⟨pub_parts x (Bool.or_eq_false_iff.1 h).1, pub_partss a (Bool.or_eq_false_iff.1 h).2⟩
end
theorem hids_w : ∀ l : List Nat, Tm.hids (l.map .w : List T) = false | [] => rfl | _ :: l => hids_w l
variable (Pm Z) in
def Rn {α} (D : List T) (p z : Nat) (m : M α) (Ψ : α → List T → Prop) : Prop :=
  Sz D p z → ∀ k, (∀ a D', Ψ a D' → MT (k a) D') → MT (m k) D
variable (Pm Z) in
def Tw {α} (D₀ : List T) (m : M α) (p z : Nat) (Φ : α → List T → Prop) : Prop := ∀ D, D₀ ⊆ D → ∀ p0 z0, p0 + p ≤ Pm → z0 + z ≤ Z →
  Rn Pm Z D p0 z0 m fun a D' => D ⊆ D' ∧ Sz D' (p0 + p) (z0 + z) ∧ Φ a D'
abbrev Tt {α} : α → List T → Prop := fun _ _ => True
section
variable {α β : Type} {m : M α} {f : α → M β} {Φ : α → List T → Prop} {Ψ : β → List T → Prop} {p' z' : Nat}
theorem Rn.pure {a : α} (h : Sz D p z → Φ a D) : Rn Pm Z D p z (pure a) Φ := fun s _ g => g a D (h s)
theorem Rn.imp {Φ'} (h : Rn Pm Z D p z m Φ) (w : ∀ a D, Φ a D → Φ' a D) : Rn Pm Z D p z m Φ' :=
  fun s k g => h s k fun a D c => g a D (w a D c)
theorem Tw.run (h : Tw Pm Z D m p' z' Φ) (a : p + p' ≤ Pm) (b : z + z' ≤ Z)
    (g : ∀ x D', D ⊆ D' → Φ x D' → Rn Pm Z D' (p + p') (z + z') (f x) Ψ) : Rn Pm Z D p z (m >>= f) Ψ :=
  fun s k c => h D (fun _ => id) p z a b s _ fun x D' e => g x D' e.1 e.2.2 e.2.1 k c
theorem Tw.pure {a : α} (h : ∀ D', D ⊆ D' → Φ a D') : Tw Pm Z D (pure a) p z Φ :=
  fun D' s _ _ _ _ => .pure fun g => ⟨fun _ => id, g.le (by omega) (by omega), h D' s⟩
theorem Tw.mono {D'} (h : Tw Pm Z D m p z Φ) (s : D ⊆ D') : Tw Pm Z D' m p z Φ := fun D2 s' => h D2 (tr s s')
theorem Tw.bind (h : Tw Pm Z D m p z Φ) (g : ∀ x D', D ⊆ D' → Φ x D' → Tw Pm Z D' (f x) p' z' Ψ) :
    Tw Pm Z D (m >>= f) (p + p') (z + z') Ψ := fun D1 s p0 z0 a b => (h.mono s).run (by omega) (by omega) fun x D2 s' c =>
  (g x D2 (tr s s') c D2 (fun _ => id) _ _ (by omega) (by omega)).imp fun _ _ e =>
    ⟨tr s' e.1, e.2.1.le (by omega) (by omega), e.2.2⟩
theorem Tw.le (h : Tw Pm Z D m p z Φ) (a : p ≤ p') (b : z ≤ z') : Tw Pm Z D m p' z' Φ := fun D1 s p0 z0 _ _ =>
  (h D1 s p0 z0 (by omega) (by omega)).imp fun _ _ e => ⟨e.1, e.2.1.le (by omega) (by omega), e.2.2⟩
theorem Tw.seq (h : Tw Pm Z D m 0 0 Φ) (g : ∀ x D', D ⊆ D' → Φ x D' → Tw Pm Z D' (f x) p z Ψ) : Tw Pm Z D (m >>= f) p z Ψ :=
  (h.bind g).le (by omega) (by omega)
theorem Tw.ret {g : α → β} (h : Tw Pm Z D m p z Φ) : Tw Pm Z D (m >>= fun x => Pure.pure (g x)) p z Tt :=
  h.bind (p' := 0) (z' := 0) fun _ _ _ _ => .pure fun _ _ => trivial
theorem Tw.pay {l} : Rq D l c → (∀ D', D ⊆ D' → (∀ x ∈ l, In D' x) → Tw Pm Z D' m p z Φ) → Tw Pm Z D m p (c + z) Φ :=
  fun ⟨X, g, l⟩ h D1 s p0 z0 a b u k e => met_grow (h (X ++ D1) (List.subset_append_of_subset_right _ s) (fun x m =>
    (g x m).mono (List.append_subset.2 ⟨by simp, List.subset_append_of_subset_right _ s⟩)) _ (fun _ => id) p0 (z0 + c) a (by omega)
    ⟨by have := u.1; simp; omega, by rw [List.countP_append, Nat.add_comm]; exact add_le_add u.2 (List.countP_le_length.trans l)⟩
    k fun x D2 d => e x D2 ⟨(List.append_subset.1 d.1).2, d.2.1.le le_rfl (by omega), d.2.2⟩)
theorem Tw.pub {l} (o : ∀ x ∈ l, x.hid = false) : Rq D l c → (∀ D', D ⊆ D' → (∀ x ∈ l, In D' x) → Tw Pm Z D' m p z Φ) →
    Tw Pm Z D m (c + p) z Φ := fun ⟨X, g, l⟩ h D1 s p0 z0 a b u k e => met_grow (h (X.filter (!·.hid) ++ D1)
  (List.subset_append_of_subset_right _ s) (fun x m y n => List.mem_append.2 ((List.mem_append.1 (g x m n)).imp
    (fun c => List.mem_filter.2 ⟨c, by simp [pub_parts x (o x m) y n]⟩) (@s _))) _ (fun _ => id) (p0 + c) z0 (by omega) b
  ⟨by have := u.1; have := List.length_filter_le (!·.hid) X; rw [List.length_append]; omega, by simpa [List.countP_filter] using u.2⟩
  k fun x D2 d => e x D2 ⟨(List.append_subset.1 d.1).2, d.2.1.le (by omega) le_rfl, d.2.2⟩)
theorem Tw.each {Θ} : ∀ (l : List α) {n D}, l.length ≤ n → (∀ a ∈ l, Tw Pm Z D (f a) p z Θ) →
    Tw Pm Z D (PrunedLedger.each f l) (n * p) (n * z) fun r _ => r.length ≤ n
  | [], _, _, _, _ => .pure fun _ _ => Nat.zero_le _
  | a :: l, n + 1, _, ln, h => ((h a (.head _)).bind fun _ _ s _ => (Tw.each l (n := n) (by simpa using ln) fun b m =>
      (h b (.tail _ m)).mono s).bind (p' := 0) (z' := 0) fun _ _ _ g => .pure fun _ _ => Nat.succ_le_succ g).le
      (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
theorem Tw.each0 {Θ} (l : List α) (h : ∀ a ∈ l, Tw Pm Z D (f a) 0 0 Θ) : Tw Pm Z D (PrunedLedger.each f l) 0 0 fun r _ => r.length ≤ l.length :=
  Tw.each l le_rfl h
theorem room {p0 z0} (u : Sz D p0 z0) (a : p0 + 0 ≤ Pm) (b : z0 + 0 ≤ Z) : Room (Pm + Z + 1) Z D := ⟨by have := u.1; omega, u.2.trans b⟩
theorem Tw.shw {x} (h : In D x) : Tw Pm Z D (shw x) 0 0 Tt :=
  fun _ s _ _ a b u _ e => ⟨[], h.mono s, room u a b, fun v => e v _ ⟨fun _ => id, u, trivial⟩⟩
theorem Tw.dec {x} (h : In D x) : Tw Pm Z D (dec x) 0 0 Tt := Tw.shw h
theorem Tw.eqT {x y} (h : In D x) (g : In D y) : Tw Pm Z D (eqT x y) 0 0 Tt :=
  fun _ s _ _ a b u _ e => ⟨[], List.append_subset.2 ⟨h.mono s, g.mono s⟩, room u a b, fun v => e v _ ⟨fun _ => id, u, trivial⟩⟩
theorem Tw.mem {x} {l : List Nat} (h : In D x) (g : ∀ v ∈ l, In D (.w v)) : Tw Pm Z D (memT x (l.map .w)) 0 0 Tt :=
  (Tw.each0 _ (List.forall_mem_map.2 fun v m => .eqT h (g v m))).ret
theorem Tw.shwz {x} (h : Rq D [x] c) : Tw Pm Z D (PrunedLedger.shw x) 0 c Tt := .pay (z := 0) h fun _ _ g => .shw (g _ (.head _))
theorem Tw.shwp {t n} {a : List Nat} (h : a.length ≤ n) : Tw Pm Z D (PrunedLedger.shw (.h t (a.map .w))) (n + 1) 0 Tt :=
  .pub (p := 0) (l := [.h t (a.map .w)]) (List.forall_mem_singleton.2 (hids_w a)) (Rq.ws a h).h fun _ _ g => .shw (g _ (.head _))
theorem Tw.ask {t n} {a : List Nat} (h : a.length ≤ n) : Tw Pm Z D (Play.ask t a : M Nat) (n + 1) 0 Tt := Tw.shwp h
theorem Tw.asks {w} {l : List Call} (h : l.length ≤ w ∧ ∀ c ∈ l, c.2.length ≤ w) :
    Tw Pm Z D (PrunedLedger.each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) l) (w * (w + 1)) 0 fun r _ => r.length ≤ w :=
  .each l h.1 fun c m => .ask (h.2 c m)
theorem Tw.got {t} (x : Option α) : Tw Pm Z D (Recursive.got t x) 0 0 fun a _ => x = some a := by
  cases x; exacts [fun _ _ _ _ _ _ _ _ _ => trivial, .pure fun _ _ => rfl]
theorem Tw.need {t} (x) : Tw Pm Z D (Recursive.need t x) 0 0 Tt := by
  cases x; exacts [fun _ _ _ _ _ _ _ _ _ => trivial, .pure fun _ _ => trivial]
theorem Tw.all {t} {f : α → M Bool} (l : List α) (h : ∀ a ∈ l, Tw Pm Z D (f a) 0 0 Tt) : Tw Pm Z D (Recursive.needAll t f l) 0 0 Tt :=
  (Tw.each0 l h).seq fun _ _ _ _ => .need _
end
/-! ### Books after x queries -/
variable {G : Sig} {E vmax x : Nat} {So : Side G → Prop} {Bo : G.Blk → Prop} {C : Pub G} {q : Query G}
structure PB (So : Side G → Prop) (Bo : G.Blk → Prop) (x : Nat) (C : Pub G) : Prop where
  l : C.L.length ≤ x
  b : ∀ b ∈ C.L, Bo b
  nd : (C.pays.map (·.1)).Nodup
  bk : ∀ y ∈ C.pays, ∀ d, (y.1, y.2 d) ∈ (C.K d).pays
  k : ∀ d, (C.K d).pays.length ≤ x ∧ (∀ y ∈ (C.K d).pays, So y.2) ∧ ∀ y ∈ (C.K d).vers, y.r ≤ x
  ld : C.landed.Nodup ∧ C.landed ⊆ C.pays.map (·.1)
def IO (So : Side G → Prop) (tip : Nat) : Ins G → Prop | .pay _ p r _ => So p ∧ r ≤ tip | .redo _ r _ => r ≤ tip | _ => True
def QO (So : Side G → Prop) (Bo : G.Blk → Prop) (tip : Nat) : Query G → Prop
  | .seen i _ => ∀ d, IO So tip (i d) | .unseen _ i => IO So tip i | .block b => Bo b | _ => True
theorem io_of {K : Book G} {tip i} (o : K.ok vmax tip i) (h : ∀ u p r f, i = .pay u p r f → So p) : IO So tip i := by
  cases i <;> try trivial
  exacts [⟨h _ _ _ _ rfl, (of_decide_eq_true o).2.2.1.1⟩, (of_decide_eq_true o).choose_spec.2.1.1]
theorem qo_of {X} (al : C.allows E vmax X q) (h : match q with
    | .seen i _ => ∀ d u p r f, i d = .pay u p r f → So p | .unseen _ i => ∀ u p r f, i = .pay u p r f → So p
    | .block b => Bo b | _ => True) : QO So Bo C.L.length q := by
  have o := (Bool.and_eq_true_iff.1 al).2
  cases q <;> first | exact h | exact fun d => io_of ((of_decide_eq_true o).1 d) (h d) | exact io_of o h
theorem PB.add (o : PB So Bo x C) (d) {i t a} (g : IO So C.L.length i) : let K := (C.K d).add t a i
    K.pays.length ≤ x + 1 ∧ (∀ y ∈ K.pays, So y.2) ∧ ∀ y ∈ K.vers, y.r ≤ x + 1 := by
  obtain ⟨a, b, c⟩ := o.k d; have := o.l
  refine ⟨by cases i <;> simp [Book.add] <;> omega, List.forall_mem_append.2 ⟨b, ?_⟩,
    List.forall_mem_append.2 ⟨fun y m => (c y m).trans (by omega), ?_⟩⟩ <;> cases i <;> simp [Ins.ver, IO] at g ⊢
  exacts [g.1, by omega, by omega]
theorem PB.up (o : PB So Bo x C) : PB So Bo (x + 1) C := ⟨o.l.trans (by omega), o.b, o.nd, o.bk, fun d =>
  ⟨(o.k d).1.trans (by omega), (o.k d).2.1, fun y m => ((o.k d).2.2 y m).trans (by omega)⟩, o.ld⟩
theorem PB.len (o : PB So Bo x C) : C.pays.length ≤ x ∧ C.landed.length ≤ x := by
  have a := (o.nd.subperm (l₂ := (C.K false).pays.map (·.1)) (List.forall_mem_map.2 fun y m =>
    List.mem_map.2 ⟨_, o.bk y m false, rfl⟩)).length_le
  have b := (o.ld.1.subperm o.ld.2).length_le
  have := (o.k false).1; simp only [List.length_map] at a b; omega
/-- the new query counted, with any part l of its new names -/
theorem PB.pre (o : PB So Bo x C) (g : QO So Bo C.L.length q) {l} (s : l.Sublist (C.news q)) {F : _ × _} {K : Bool → Book G} {t}
    (e : ∀ d, (K d).pays = (C.pre d q).pays ∧ (K d).vers = (C.pre d q).vers) :
    PB So Bo (x + 1) ⟨⟨C.pays ++ l, F.1, F.2⟩, t, C.L, K, C.landed⟩ := by
  refine ⟨o.up.l, o.b, (add_nd o.nd q).sublist ((s.append_left _).map _), fun y m d => (e d).1 ▸ ?_, fun d => ?_, o.ld.1,
    List.Subset.trans o.ld.2 (List.map_subset _ (List.subset_append_left ..))⟩
  · refine (List.mem_append.1 m).elim (fun m => ?_) fun m => look_mem ((mem_news (s.subset m)).2.2 d)
    have := o.bk y m d; cases q <;> first | exact this | exact List.mem_append_left _ this
  · simp only [e]; cases q <;> first | exact o.up.k d | exact o.add d (g d)
theorem PB.after (o : PB So Bo x C) (g : QO So Bo C.L.length q) {a} (j : ∀ l, a = .joined l →
    (l.map (·.1)).Sublist (((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·))) : PB So Bo (x + 1) (C.after E q a) := by
  have u := o.up
  unfold Pub.after Pub.book; split
  · exact ⟨u.l, u.b, u.nd, fun y m d => List.mem_append_left _ (o.bk y m d), fun d => o.add d (g d), u.ld⟩
  · exact o.pre g (.refl _) (F := (_, _)) fun _ => ⟨rfl, rfl⟩
  · refine ⟨u.l, u.b, u.nd, fun y m e => ?_, fun e => ?_, u.ld⟩ <;> simp only [Function.update_apply] <;> split
    exacts [by subst e; exact List.mem_append_left _ (o.bk y m _), o.bk y m e, o.add _ g, u.k e]
  · exact o.pre g (.refl _) (F := (_, _)) fun _ => ⟨rfl, rfl⟩
  · exact ⟨u.l, u.b, u.nd, u.bk, u.k, u.ld⟩
  · have j := j _ rfl
    have m := fun y h => List.mem_filter.1 ((List.mem_insertionSort _).1 (j.subset (a := y) h))
    exact ⟨by have := o.l; simpa, List.forall_mem_append.2 ⟨o.b, List.forall_mem_singleton.2 g⟩, u.nd, u.bk, u.k,
      List.nodup_append.2 ⟨o.ld.1, ((List.perm_insertionSort ..).nodup_iff.2 (o.nd.filter _)).sublist j,
        fun a c b d e => of_decide_eq_true (m b d).2 (e ▸ c)⟩, List.append_subset.2 ⟨o.ld.2, fun y h => (m y h).1⟩⟩
  · exact ⟨u.l, u.b, u.nd, u.bk, u.k, u.ld⟩
theorem keys_sub {α} {f : Nat → Option α} {g : α → Nat} : ∀ l : List Nat,
    ((l.filterMap fun u => (f u).map fun x => (u, g x)).map (·.1)).Sublist l
  | [] => .slnil
  | u :: l => by rw [List.filterMap_cons]; cases f u; exacts [(keys_sub l).cons _, (keys_sub l).cons₂ _]
theorem PB.vers (o : PB So Bo x C) (g : QO So Bo C.L.length q) : (∀ y ∈ C.vers false q, y.r ≤ x + 1) ∧
    (∀ y ∈ (C.add E q).pays, ∀ d, So (y.2 d)) ∧ C.pays.length + (C.news q).length ≤ x + 1 := by
  have := o.pre g (.refl _) (F := ([], [])) (t := 0) (K := (C.pre · q)) fun _ => ⟨rfl, rfl⟩
  refine ⟨fun y m => (this.k false).2.2 y ?_, fun y m d => (this.k d).2.1 _ (this.bk y m d), by simpa using this.len.1⟩
  cases q <;> try cases m
  · exact List.mem_append_right _ m
  · obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact List.mem_of_find?_eq_some e
theorem vers_after (d a) : ((C.after E q a).K d).vers.length ≤ (C.K d).vers.length + 1 := by
  have : ∀ (K : Book G) t a i, (K.add t a i).vers.length ≤ K.vers.length + 1 := fun K t a i => by
    simpa [Book.add] using Option.length_toList_le
  unfold Pub.after Pub.book; split <;> try first | exact Nat.le_succ _ | exact this _ C.t _ _ | exact this _ C.t (.inr C.t) _
  simp only [Function.update_apply]; split
  exacts [by subst d; exact this .., Nat.le_succ _]
/-! ### Adversaries with at most h calls and n queries -/
variable (E vmax) (S : Scheme G) (X : Pub G → Query G → Bool) (wc : G.Call → Prop) (wq : Query G → Prop)
/-- on ω and side b the run has at most h calls, each passing wc, and at most n queries, each passing wq -/
def Keeps (ω : G.ι → Nat) (b : Bool) : Adv G → Nat → Nat → Pub G → Priv G → Prop
  | .out _, _, _, _, _ => True
  | .call c k, h, n, C, σ => let r := S.call c ω C.L σ.box; 0 < h ∧ wc c ∧ Keeps ω b (k r.1) (h - 1) n C { σ with box := r.2 }
  | .query q k, h, n, C, σ => let r := if C.allows E vmax X q then answer E S ω b C σ q else (.refused, σ)
    0 < n ∧ wq q ∧ Keeps ω b (k r.1) h (n - 1) (C.after E q r.1) r.2
def Makes (A : Adv G) (h n : Nat) : Prop := ∀ ω b, Keeps E vmax S X wc wq ω b A h n .init ⟨fun _ => none, S.box, [], [], []⟩
def cut [DecidablePred wc] [DecidablePred wq] : Adv G → Nat → Nat → Adv G
  | .out b, _, _ => .out b
  | .call c k, h, n => if 0 < h ∧ wc c then .call c fun r => cut (k r) (h - 1) n else .out false
  | .query q k, h, n => if 0 < n ∧ wq q then .query q fun r => cut (k r) h (n - 1) else .out false
def Within : Adv G → Nat → Nat → Prop
  | .out _, _, _ => True | .call c k, h, n => 0 < h ∧ wc c ∧ ∀ r, Within (k r) (h - 1) n
  | .query q k, h, n => 0 < n ∧ wq q ∧ ∀ r, Within (k r) h (n - 1)
variable {E vmax S X wc wq} [DecidablePred wc] [DecidablePred wq]
theorem cut_fit (A : Adv G) : ∀ h n, Within wc wq (cut wc wq A h n) h n := by
  induction A with
  | out => intros; trivial
  | call c k ih => intro h n; rw [cut]; split; exacts [⟨And.left ‹_›, And.right ‹_›, fun _ => ih ..⟩, trivial]
  | query q k ih => intro h n; rw [cut]; split; exacts [⟨And.left ‹_›, And.right ‹_›, fun _ => ih ..⟩, trivial]
theorem cut_adv {A h n} (g : Makes E vmax S X wc wq A h n) (N l) :
    advantage E vmax S X N l A = advantage E vmax S X N l (cut wc wq A h n) := by
  have : ∀ ω b, play E vmax S X ω b (cut wc wq A h n) = play E vmax S X ω b A := fun ω b => by
    have g := g ω b; unfold play
    generalize Pub.init = C at *; generalize Priv.mk .. = σ at *
    clear * - g
    induction A generalizing h n C σ with
    | out => rfl
    | call c k ih => rw [cut, if_pos ⟨g.1, g.2.1⟩]; exact ih _ _ _ g.2.2
    | query q k ih => rw [cut, if_pos ⟨g.1, g.2.1⟩]; exact ih _ _ _ g.2.2
  simp only [advantage, this]
theorem cut_makes (A : Adv G) (h n) : Makes E vmax S X wc wq (cut wc wq A h n) h n := fun ω b => by
  generalize Pub.init = C; generalize Priv.mk .. = σ
  induction A generalizing h n C σ with
  | out => trivial
  | call c k ih => rw [cut]; split; exacts [⟨And.left ‹_›, And.right ‹_›, ih ..⟩, trivial]
  | query q k ih => rw [cut]; split; exacts [⟨And.left ‹_›, And.right ‹_›, ih ..⟩, trivial]
end PrivacyGame
