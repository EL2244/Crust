import WalletProgram.OnceWorldSide
import WalletProgram.CloseFeedRings
/-! Induction over moves for what reads states, flags, keys of records, disks and forms only. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
def Host.kx (h : Host P) := (h.st, h.ln.mix, h.ln.cold)
def World.kx (w : World P) := (w.hosts.map (·.kx), w.snaps, w.recs.map fun r => (r.lie, r.key, r.k), w.files, w.forms)
theorem ring_kx {g b} : (w.ring g b).kx = w.kx := by unfold World.ring; split <;> rfl
theorem at_kx {i f} (h : ∀ x, (f x).kx = x.kx) : (w.at i f).kx = w.kx := Prod.ext (map_modify' h ..) rfl
theorem map_kx {l : List (Host P)} {f : Host P → Host P} (h : ∀ x, (f x).kx = x.kx) : (l.map f).map (·.kx) = l.map (·.kx) := by rw [map_map]; exact map_congr_left fun x _ => h x
theorem answer_kx {k co no} : (answer E w k co no).kx = w.kx := by
  unfold answer; split; rfl; split; rfl
  rename_i r a _ _ _; simp only [ring_def, World.kx, map_map, map_set, Prod.mk.injEq, and_true, true_and]; constructor
  · conv => rhs; rw [← zipIdx_map_fst 0 w.hosts, map_map]
    exact map_congr_left fun x _ => by simp only [Function.comp]; split <;> rfl
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 a; apply ext_getElem?; intro j; simp only [getElem?_set, getElem?_map, length_map]; split; subst j; simp [l]; rfl
theorem mine_kx {c b} : (mine E w c b).kx = w.kx := by
  simp only [mine, ring_def]; exact Prod.ext (map_kx fun _ => by repeat' split
                                                                 all_goals rfl) rfl
variable (E) in
/-- C: of coins; A: of the user's acts -/
structure KeepX (C : N.I → Prop) (A : World P → Nat → Nat → Prop) (X : World P → Prop) : Prop where
  of : ∀ {w v}, v.kx = w.kx → X w → X v
  feed : ∀ {w i co x}, C co → (∀ j a g h, x = .act j a g h → A w i j) → X w → X (feed E i co w x)
  boot : ∀ {w v i own grp born upto src adv ro on co}, move E w (.boot i own grp born upto src adv ro on co) = some v → X w → X v
  image : ∀ {w i s h}, s ∈ w.snaps → h.kx = s.kx → X w → X (put w i h)
  lie : ∀ {w} {r : Rec P}, r.key = none → X w → X { w with recs := w.recs ++ [r] }
variable {C A} {X : World P → Prop} (k : KeepX E C A X)
theorem fold_x {α} {f : World P → α → World P} : ∀ {l w}, (∀ w, ∀ a ∈ l, X w → X (f w a)) → X w → X (foldl f w l)
  | [], _, _, t => t | a :: l, w, h, t => fold_x (l := l) (fun w b m => h w b (mem_cons_of_mem _ m)) (h w a mem_cons_self t)
include k
attribute [local irreducible] HushGames.feed HushGames.answer in
theorem KeepX.pass {i h sl co} (c : C co) (t : X w) : X (pass E w i h sl co) := by
  unfold HushGames.pass; extract_lets w1 nw net w2 w3 w5 w4
  have hn (w y) (t : X w) : X (net w y) := by simp only [net]; split; exact k.feed c nofun t; exact t
  have h2 : X w2 := fold_x (fun w a _ => hn w a) (hn _ _ (k.of (at_kx fun _ => rfl) (k.of (v := w1) (by simp only [w1]; split; rfl; exact at_kx fun _ => rfl) t)))
  have h3 : X w3 := fold_x (fun w a _ t => by
    dsimp only; split; exact t; split; exact k.of (at_kx fun _ => rfl) t
    exact k.feed c nofun (k.of (w := answer E w a.2 co false) (Prod.ext rfl (Prod.ext rfl (Prod.ext (map_modify' (by exact fun _ => rfl) ..) rfl))) (k.of answer_kx t))) h2
  have h4 : X w4 := by simp only [w4]; split; exact k.feed c nofun h3; exact k.feed c nofun (k.feed c nofun h3)
  exact k.of (at_kx fun _ => by split <;> rfl) (fold_x (fun _ a m => k.feed c (by rintro _ _ _ _ rfl; simp at m)) h4)
theorem KeepX.move {m} (c : C m.co) (a : ∀ i x s co u, m = .act i x s co → u.kx = w.kx → u.chains = w.chains → A u i (x.getRight?.getD w.acts.length)) (t : X w) (e : move E w m = some v) : X v := by
  have e0 := e
  cases m <;> simp only [HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at e
  case boot => exact k.boot e0 t
  case image => obtain ⟨s, a, rfl⟩ := e; exact k.image (mem_of_getElem? (Option.filter_eq_some_iff.1 a).1) rfl t
  case lose => obtain ⟨-, rfl⟩ := e; exact k.of (Prod.ext (map_kx fun _ => by split <;> rfl) rfl) t
  case act => obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e; exact k.feed c (by rintro _ _ _ _ ⟨⟩; exact a _ _ _ _ _ rfl (by split <;> rfl) (by split <;> rfl)) (k.of (by split <;> rfl) t)
  case drop => obtain ⟨_, -, rfl⟩ := e; exact k.feed c nofun (k.of (Prod.ext (map_kx fun _ => rfl) rfl) t)
  case new => exact e.2 ▸ k.of (w := w) rfl t
  case wait => exact e ▸ k.of (w := w) rfl t
  case mean => obtain ⟨_, -, rfl⟩ := e; exact k.of (w := w) rfl t
  case lie => exact e ▸ k.lie rfl t
  case press => exact e ▸ k.of answer_kx t
  case reply => obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e; exact k.feed c nofun t
  case forge => obtain ⟨_, -, _, -, rfl⟩ := e; exact k.feed c nofun t
  case net => exact e.2 ▸ k.feed c nofun t
  case mine => obtain ⟨_, -, _, -, _, -, rfl⟩ := e; exact k.of mine_kx t
  case pass => obtain ⟨_, -, rfl⟩ := e; exact k.pass c t
  all_goals exact e ▸ k.feed c nofun t
omit k
theorem KeepX.play (k : KeepX E U.word (fun _ _ _ => True) X) (z : X {}) (p : Play U E w) : X w := by
  induction p with | nil => exact z | cons _ e h i => obtain ⟨_, _, a, rfl⟩ := step_inv e; exact k.of ring_kx (k.move h.co (fun _ _ _ _ _ _ _ _ => trivial) i a)
theorem ask_key {i h c co m id q} : ∃ r, (onAsk E w i h c co m id q).recs = w.recs ++ [r] ∧ r.lie = false ∧ ∀ κ ∈ r.key, (id, P.about q) ∉ h.ln.know ∧ h.ln.mix = false ∧ h.ln.cold = false ∧
    actOf E w h m id q = w.acts[id]? ∧ h.e.armed ≠ [] ∧ κ.1.head? = some (tipOf c) ∧ κ.2.2.2.2 = h.born :: h.ln.nay.length :: h.ln.words := by
  refine ⟨_, congrArg (· ++ _) ?_, rfl, fun κ u => ?_⟩
  · dsimp only; split <;> simp only [World.at, ring_def]
  obtain ⟨a, u', rfl⟩ := Option.map_eq_some_iff.1 u; clear u; obtain ⟨u, t⟩ := Option.filter_eq_some_iff.1 u'; simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
  refine ⟨by simpa using t.1.1.1, t.1.1.2, t.1.2, by unfold actOf; rw [if_neg (by exact Bool.eq_false_iff.1 t.2), u]; rfl, fun n => ?_, rfl, rfl⟩
  rw [map_eq_nil_iff.1 n] at u; cases u
theorem emit_recs {i co o} : (emit E i co w o).recs = w.recs ∨ ∃ r, (emit E i co w o).recs = w.recs ++ [r] ∧ r.lie = false := by
  cases a : w.hosts[i]?; exact .inl (by unfold emit; rw [a])
  by_cases n : ∀ m j q, o ≠ .ask m j q; exact .inl (emit_once a n).2.1
  simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m, j, q, rfl⟩ := n; unfold emit; rw [a]; exact .inr (ask_key.imp fun _ t => ⟨t.1, t.2.1⟩)
/-- a hostile host's request has no key -/
theorem lie_key (p : Play U E w) : ∀ r ∈ w.recs, r.lie = true → r.key = none := by
  let X (w : World P) := ∀ r ∈ w.kx.2.2.1, r.1 = true → r.2.1 = none
  have cl {w i co h old tok os} (t : X w) : X (close E w i co h old tok os) := by
    obtain ⟨g, al, e, -⟩ := close_eq (E := E) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := os); rw [e]
    exact fold_x (X := X) (fun w o _ t => by
      rcases emit_recs (E := E) (w := w) (i := i) (co := co) (o := o) with e | ⟨r, e, n⟩ <;> simp only [X, World.kx, e]; exact t
      rw [map_append]; exact forall_mem_append.2 ⟨t, by simp [n]⟩) (by exact t)
  have pt {w i h} (t : X w) : X (put w i h) := by
    simp only [X, World.kx, put, map_map]; exact forall_mem_map.2 fun r m => by have := t _ (mem_map_of_mem m); dsimp only [Function.comp]; split <;> exact this
  exact fun r m => KeepX.play (X := X) ⟨fun e t => by unfold X; rwa [e], fun _ _ t => by unfold feed; split; exact t; exact cl t, fun h t => by obtain ⟨_, _, _, _, -, rfl⟩ := boot_inv h; exact cl (pt t), fun _ _ => pt,
    fun n t => by simp only [X, World.kx, map_append]; exact forall_mem_append.2 ⟨t, by simp [n]⟩⟩ nofun p _ (mem_map_of_mem m)
theorem close_kx {i co h old tok os} (l : i < w.hosts.length) : let v := close E w i co h old tok os
    v.hosts.map (·.kx) = (w.hosts.map (·.kx)).set i h.kx ∧ ∃ t, v.snaps = w.snaps ++ [t] ∧ t.kx = h.kx ∧ t.heard = h.heard ∧ ∀ k ∈ tok, (w.now, co, k) ∈ t.ln.pub := by
  obtain ⟨g, al, e, p, q⟩ : ∃ g al, close E w i co h old tok os = (let u := os.foldl (emit E i co) { w with hosts := w.hosts.set i g, alarm := al }; { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (P.disk h.st).1 }) ∧
      (∀ k ∈ tok, (w.now, co, k) ∈ g.ln.pub) ∧ g.kx = h.kx ∧ g.heard = h.heard := by
    refine ⟨_, _, by unfold close; simp only [ring_def]; rfl, fun k u => by cases u; exact mem_cons_self, ?_⟩
    generalize (@ite _ _ (_) (some Tok.start) tok) = tk; generalize (_ == old || _) = b; cases tk <;> cases b <;> exact ⟨rfl, rfl⟩
  rw [e]; extract_lets u v; have a : u.hosts.map (·.kx) = (w.hosts.set i g).map (·.kx) := by have := congrArg (map fun y => (y.1.1, y.2)) (show u.hosts.map (·.kq) = _ from emits_kq); rw [map_map, map_map] at this; exact this
  rw [map_set, q.1] at a; obtain ⟨t, x, y, z⟩ := emits_at (E := E) (co := co) os (w := { w with hosts := w.hosts.set i g, alarm := al }) (getElem?_set_self l)
  refine ⟨a, t, congr (congrArg _ (show u.snaps = w.snaps from congrArg (·.2.1) (show u.key = _ from emits_key))) (congrArg Option.toList x), ?_, (congrArg HE.heard y :).trans q.2, z ▸ p⟩
  have := congrArg (·[i]?) a; simp only [getElem?_map, u, x] at this; rw [getElem?_set_self (by simpa using l)] at this; exact Option.some.inj this
attribute [local irreducible] close in
/-- states of lines that are unmixed and never lost or changed their advice -/
theorem clean_ind {Φ : P.St → Prop} {T : N.Hdr → Prop} (new : ∀ g fs r, Φ (P.boot g fs P.adv0 r).1) (load : ∀ g fs r s, Φ s → Φ (P.boot g fs (P.disk s).2 r).1)
    (st : ∀ s t co x, Φ s → (∀ a hs pf m, x = .net a hs pf m → (∀ y ∈ hs, T y) ∧ U.msg m) → Φ (P.step s t co x).1) (p : Play U E w) (tr : ∀ s ∈ w.snaps, ∀ y ∈ s.heard, T y) : ∀ s ∈ w.snaps, s.ln.mix = false → s.ln.cold = false → Φ s.st := by
  let H (s : Host P) := (∀ y ∈ s.heard, T y) ∧ ∀ t c a hs pf m, (t, c, Tok.net a hs pf m) ∈ s.ln.pub → U.msg m
  let C (y : P.St × Bool × Bool) := y.2.1 = false → y.2.2 = false → Φ y.1
  let X (w : World P) := (∀ s ∈ w.kx.2.1, H s) → ∀ y ∈ w.kx.1 ++ w.kx.2.1.map (·.kx), C y
  have cl {w i co h old tok os} (l : i < w.hosts.length) (t : X w) (c : (∀ s ∈ w.snaps, H s) → (∀ y ∈ h.heard, T y) → (∀ a hs pf m, tok = some (.net a hs pf m) → U.msg m) → C h.kx) : X (close E w i co h old tok os) := by
    obtain ⟨a, s, b, d, e, f⟩ := close_kx (E := E) (co := co) (h := h) (old := old) (tok := tok) (os := os) l; simp only [X, World.kx, a, b, map_append, forall_mem_append, forall_mem_singleton, map_singleton, d] at t ⊢
    intro ⟨x, y⟩; have z := c x (e ▸ y.1) fun _ _ _ _ u => y.2 _ _ _ _ _ _ (f _ u); exact ⟨fun k m => (mem_or_eq_of_mem_set m).elim ((t x).1 k) (· ▸ z), (t x).2, z⟩
  have pt {w i h} (t : X w) (c : (∀ s ∈ w.snaps, H s) → C h.kx) : X (put w i h) := fun x y m => (mem_append.1 m).elim (fun m => by
    obtain ⟨g, u, rfl⟩ := mem_map.1 m; simp only [put] at u; split at u
    · exact (mem_or_eq_of_mem_set u).elim (fun u => t x _ (mem_append_left _ (mem_map_of_mem u))) (· ▸ c x)
    · exact (mem_append.1 u).elim (fun u => t x _ (mem_append_left _ (mem_map_of_mem u))) (mem_singleton.1 · ▸ c x)) fun m => t x y (mem_append_right _ m)
  refine fun s m => KeepX.play (X := X) ⟨fun e t => by unfold X; rwa [e], fun {w i co x} _ _ t => ?_, fun {w v i own grp born upto src adv ro on co} e t => ?_, fun m e t => pt t fun x => e ▸ t x _ (mem_append_right _ (mem_map_of_mem m)), fun _ t => t⟩
    nofun p (fun s m => ⟨tr s m, by cases p with | nil => cases m | cons _ _ h => exact (h.st s m).2⟩) _ (mem_append_right _ (mem_map_of_mem m))
  · unfold feed; split; exact t
    rename_i h0 hh; extract_lets _ _ h1; rename_i h _
    have e1 : h1.kx = h0.kx := by simp only [h1]; split <;> rfl
    have e : h.kx = h0.kx := by simp only [h]; split <;> exact e1
    exact cl (List.getElem?_eq_some_iff.1 hh).1 t fun y a b c d => st _ _ _ _ ((e ▸ t y _ (mem_append_left _ (mem_map_of_mem (mem_of_getElem? hh))) : C h.kx) c d) (by
      rintro _ _ _ _ rfl; exact ⟨fun z u => a z (mem_append_left _ u), b _ _ _ _ rfl⟩)
  · simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e; obtain ⟨_, gd, rfl⟩ := e
    have li : i ≤ w.hosts.length := by simp [guard] at gd; exact gd.1
    have bt {g old tok os} (c : (∀ s ∈ w.snaps, H s) → C g.kx) : X (close E (put w i g) i co g old tok os) := cl (by simp only [put]; split <;> simp <;> omega) (pt t c) fun x _ _ => c x
    refine bt fun x a b => ?_
    simp only [Host.kx, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at a b ⊢; obtain ⟨b, rfl⟩ := b
    generalize hs : src.getLeft?.bind _ = sn at a b ⊢; cases sn with
    | none => exact new ..
    | some y =>
      obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 hs; rw [Option.filter_some] at a b; split at b; rotate_left; simp at b
      rename_i q; rw [if_pos q] at a; exact load _ _ _ _ (t x _ (mem_append_right _ (mem_map_of_mem (mem_of_getElem? u))) a b)
end LedgerRules.HushGames
