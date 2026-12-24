import PrunedLedger.Derivations
import PrunedLedger.CacheSoundness
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {r : Row} {D : List Call}
  {ds ds' : List Step} {a a' W : Nat} {ch : Chain}
local notation "CL" => Clause T H S G r D ds
local notation "TR" => Tru T H S G r D ds
theorem sub_flat' {α β} {l : List α} {f : α → List β} {D x} (h : l.flatMap f ⊆ D) (m : x ∈ l) : f x ⊆ D :=
  fun _ q => h (List.mem_flatMap.2 ⟨x, m, q⟩)
theorem flat_sub' {α β} {l : List α} {f : α → List β} {D} (h : ∀ x ∈ l, f x ⊆ D) : l.flatMap f ⊆ D :=
  fun _ q => let ⟨x, m, q⟩ := List.mem_flatMap.1 q; h x m q
def Up (T : Table) (H : Hash Nat) (D : List Call) (a b : Nat) : Prop := ∃ ls, Lifts T H a ls b ∧ ∀ l ∈ ls, l.calls H ⊆ D
theorem Clause.mono {p q : Nat → Prop} (h : ∀ w, p w → q w) (u : ∀ x w sp c, .pay x w sp c ∈ ds → Up T H D x.an a →
    Up T H D x.an a') {c} (k : CL a p c) : CL a' q c := by
  unfold Clause at k ⊢; split at k <;> try exact k
  exacts [k.imp (h _) (h _), k.imp (h _) (h _),
    let ⟨x, w, sp, c, ls, m, e, l⟩ := k; let ⟨ls', l'⟩ := u x w sp c m ⟨ls, l⟩; ⟨x, w, sp, c, ls', m, e, l'⟩]
theorem Tru.zero : TR a 0 := fun _ z _ => z
theorem Tru.intro {c} (m : c ∈ D) (k : CL a (TR a) c) : TR a (c.val H) :=
  fun p z h => h c m (k.mono (fun _ t => t p z h) fun _ _ _ _ _ u => u)
theorem Tru.cases (t : TR a W) : W = 0 ∨ ∃ c ∈ D, W = c.val H ∧ CL a (TR a) c :=
  t (fun W => W = 0 ∨ ∃ c ∈ D, W = c.val H ∧ CL a (TR a) c) (.inl rfl) fun c m k => .inr ⟨c, m, rfl, k.mono
    (by rintro _ (rfl | ⟨c, m, rfl, k⟩); exacts [.zero, .intro m k]) fun _ _ _ _ _ u => u⟩
theorem Tru.inv (C : Clean H D) {c} (m : c ∈ D) (t : TR a (c.val H)) : CL a (TR a) c := by
  obtain ⟨c', m', e, k⟩ := t.cases.resolve_left (C.2 c m)
  exact C.1 c m c' m' e ▸ k
theorem Tru.move (u : ∀ x w sp c, .pay x w sp c ∈ ds → Up T H D x.an a → Up T H D x.an a') (t : TR a W) : TR a' W :=
  t _ .zero fun _ m k => .intro m (k.mono (fun _ t => t) u)
theorem Lifts.trans : ∀ {l l' a b c}, Lifts T H a l b → Lifts T H b l' c → Lifts T H a (l ++ l') c
  | [], _, _, _, _, h, g => (show _ = _ from h) ▸ g
  | _ :: _, _, _, _, _, h, g => ⟨h.1, h.2.1, h.2.2.trans g⟩
theorem Lifts.nz (C : Clean H D) : ∀ {l a b}, Lifts T H a l b → (∀ x ∈ l, x.calls H ⊆ D) → a ≠ 0 → b ≠ 0
  | [], _, _, h, _, z => (show _ = _ from h) ▸ z
  | x :: _, _, _, h, s, _ => h.2.2.nz C (fun y m => s y (.tail _ m)) (M.nz C (s x (.head _) (.head _)))
theorem join_iff {b u v p} : CL a p (jt b, [u, v]) ↔ p u ∧ p v := by cases b <;> rfl
theorem adds_ok {p : Pol} {m n' t'} (p1 : 1 ≤ p.thr) (pc : p.calls ⊆ D) : ∀ {l t} {l0 : List Slot} {n},
    Adds H S p.root m l n t n' t' → l0.map (·.place) ⊆ t → n + l0.length = p.thr → (l0.map (·.place)).Nodup → (∀ s ∈ l0, s.Signed H S p.root m) →
    (∀ s ∈ l ++ l0, s.calls H ⊆ D ∧ s ∈ slotsOf ds) → OkP H S D ds n' t' m (p.avk H)
  | [], _, l0, _, h, u, a, b, c, d => ⟨p, l0, rfl, p1, h.1 ▸ a, by first | exact h.2 ▸ u | exact u.trans h.2, b, c,
      List.append_subset.2 ⟨pc, flat_sub' fun s m => (d s m).1⟩, fun s m => (d s m).2⟩
  | s :: l, _, l0, n, h, u, a, b, c, d => adds_ok p1 pc (l0 := s :: l0) h.2.2.2 (List.cons_subset_cons _ u) (by have := h.2.2.1; simp; omega)
      (List.nodup_cons.2 ⟨fun q => h.2.1 (u q), b⟩) (List.forall_mem_cons.2 ⟨h.1, c⟩) fun x m => d x (List.perm_middle.subset m)
theorem Pol.eq (C : Clean H D) {p q : Pol} (a : p.calls ⊆ D) (b : q.calls ⊆ D) (e : p.avk H = q.avk H) : p = q := by
  have := (inj C (a (.head _)) (b (.head _)) e).2; cases p; cases q; simpa using this
theorem Take.tru (C : Clean H D) {t : Take} {tk} (k : t.Ok T H S G r tk) (s : t.calls H r ⊆ D)
    (m : t ∈ ds.flatMap (·.takes)) (h : ∀ w ∈ tk, TR a w) : ∀ w ∈ t.adds H, TR a w := by
  have sl : t.slots ⊆ slotsOf ds := sub_flat' (fun _ a => a) m
  cases t with
  | join b u v => exact List.forall_mem_singleton.2 (.intro (s (.head _)) (join_iff.2 ⟨h _ k.1, h _ k.2⟩))
  | split b u v => simpa [Take.adds] using join_iff.1 (Tru.inv C (s (.head _)) (h _ k))
  | dl A cc x => exact List.forall_mem_singleton.2 (.intro (s (.head _)) ⟨x, m, k.2⟩)
  | dr u cc t => exact List.forall_mem_singleton.2 (.intro (s (.head _)) ⟨t, m, k.2⟩)
  | grow n u v t t' =>
    obtain ⟨f, p, l, e, b1, b2, b3, b⟩ := Tru.inv C (s (.tail _ (.head _))) (h _ k.1)
    exact List.forall_mem_singleton.2 (.intro (s (.head _)) ⟨f, p, l, e, b1, b2, fun _ q => k.2 (b3 q), b⟩)
  | ok p u x l n t =>
    simp only [Take.calls, List.cons_append, List.cons_subset, List.append_subset] at s
    obtain ⟨s1, ⟨s2, s3⟩, s4⟩ := s
    refine List.forall_mem_singleton.2 (.intro s1 ?_)
    have d : ∀ y ∈ l, y.calls H ⊆ D ∧ y ∈ slotsOf ds := fun y q => ⟨sub_flat' s4 q, sl q⟩
    cases x with
    | none => exact ⟨k.1, adds_ok k.2.1 s3 (l0 := []) k.2.2 nofun rfl .nil nofun (by simpa using d)⟩
    | some x =>
      obtain ⟨-, p', l0, e, b1, b2, b3, b4, b5, b6, b7⟩ := Tru.inv C (s2 (.head _)) (h _ k.2.1)
      rw [List.append_subset] at b6
      obtain rfl := Pol.eq C s3 b6.1 e
      exact ⟨k.1, adds_ok b1 s3 k.2.2 b3 b2 b4 b5 (List.forall_mem_append.2 ⟨d, fun y q => ⟨sub_flat' b6.2 q, b7 q⟩⟩)⟩
  | si A tx j Ap x t =>
    simp only [Take.calls, List.cons_append, List.cons_subset (a := (Tag.is, _))] at s
    refine List.forall_mem_singleton.2 (.intro s.1 ?_)
    have s2 := List.append_subset.1 (show ((_ :: x.calls H r j) ++ _) ⊆ D from s.2)
    rcases k with k | k | ⟨f, k1, k2⟩
    exacts [⟨x, .inl k, s2.1, sl⟩, ⟨x, .inr (.inl k), s2.1, sl⟩, by
      simp only [Au.calls, f, if_true, List.cons_subset, List.append_subset] at s2
      obtain ⟨-, p', l0, e, b1, b2, b3, b4, b5, b6, b7⟩ := Tru.inv C s2.2.1 (h _ k2)
      rw [List.append_subset] at b6
      obtain rfl := Pol.eq C (p := x.pol) (fun _ q => s2.1.2.1.1 (List.mem_append_left _ (List.mem_append_left _ q))) b6.1 e
      refine ⟨{ x with slots := l0 }, .inr (.inr ⟨f, k1, b1, by simpa using b2, b5, b4⟩), ?_, b7⟩
      simp only [Au.calls, f, List.cons_subset, List.append_subset]
      exact ⟨s2.1.1, ⟨s2.1.2.1.1, b6.2⟩, s2.1.2.2⟩]
theorem Takes.tru (C : Clean H D) : ∀ {l tk}, Takes T H S G r W l tk → (∀ t ∈ l, t.calls H r ⊆ D ∧ t ∈ ds.flatMap (·.takes)) →
    (∀ w ∈ tk, TR a w) → TR a W
  | [], _, k, _, h => h _ k
  | t :: _, _, k, s, h => k.2.tru C (fun t m => s t (.tail _ m))
      (List.forall_mem_append.2 ⟨t.tru C k.1 (s t (.head _)).1 (s t (.head _)).2 h, h⟩)
theorem Der.mem : ∀ {ds}, Der T H S G dc r ds → ∀ s ∈ ds, ∃ ds', ds' ⊆ ds ∧ Der T H S G dc r ds' ∧
    s.Ok T H S G dc r (ds'.map (·.out H dc))
  | [], _ => nofun
  | _ :: ds, d => List.forall_mem_cons.2 ⟨⟨ds, fun _ => .tail _, d.2, d.1⟩,
      fun s m => let ⟨x, a, b⟩ := d.2.mem s m; ⟨x, fun _ q => .tail _ (a q), b⟩⟩
theorem Step.Ok.vRest {x w sp c o} (k : Step.Ok T H S G dc r o (.pay x w sp c)) : VRest H (T.par r) x w sp := by
  cases c <;> exact k.1
theorem Der.pay (C : Clean H D) (d : Der T H S G dc r ds) (s : derCalls T H dc r ds ⊆ D) {x w sp c}
    (m : .pay x w sp c ∈ ds) : x.an ≠ 0 := by
  obtain ⟨_, -, -, k⟩ := d.mem _ m
  rw [k.vRest.1]; exact nz C (sub_flat' s m (.tail _ (.tail _ (.head _))))
theorem root_true' (C : Clean H D) (d0 : Der T H S G dc r ds) (s : derCalls T H dc r ds ⊆ D) : ∀ {ds'}, ds' ⊆ ds →
    Der T H S G dc r ds' → ∀ W a, (.it, [W, a]) ∈ D → H .it [W, a] ∈ ds'.map (·.out H dc) → TR a W
  | x :: ds', u, d, W, a, m, o => by
    have ih := root_true' C d0 s (fun _ q => u (.tail _ q)) d.2
    refine (List.mem_cons.1 o).elim (fun e => ?_) (ih W a m)
    have mx := u (.head _); have sx := sub_flat' s mx
    have e := C.1 _ m _ (sx (.head _)) e
    cases x <;> cases e
    · exact .intro (sx (.tail _ (.head _))) ⟨_, _, _, _, [], mx, rfl, rfl, nofun⟩
    · have sx := List.append_subset.1 (List.cons_subset.1 sx).2
      refine d.1.2.tru C (fun t q => ⟨sub_flat' sx.2 q, List.mem_flatMap.2 ⟨_, mx, q⟩⟩)
        (List.forall_mem_cons.2 ⟨.zero, List.forall_mem_map.2 fun k q => ?_⟩)
      have sk := sub_flat' sx.1 q
      have sk := List.cons_subset.1 sk
      have t := ih _ _ sk.1 (d.1.1 k q).1
      rcases (d.1.1 k q).2 with g | ⟨n, m, avk, u, u', g, e⟩
      swap
      · have c : (Tag.ok, n :: m :: avk :: u) ∈ D := sub_flat' sx.2 g (.tail _ (.head _))
        rw [e] at t ⊢; have z := Tru.inv C c t; exact .intro c z
      refine t.move fun x w sp c mp ⟨ls, l1, l2⟩ => g.elim
        (fun z => absurd z (l1.nz C l2 (d0.pay C s mp))) fun l => ⟨_, l1.trans l,
          List.forall_mem_append.2 ⟨l2, fun _ => sub_flat' sk.2⟩⟩
theorem root_true (C : Clean H D) (d : Der T H S G dc r ds) (s : derCalls T H dc r ds ⊆ D) (m : (.it, [W, a]) ∈ D)
    (o : H .it [W, a] ∈ ds.map (·.out H dc)) : TR a W := root_true' C d s (fun _ a => a) d W a m o
theorem Der.outs (E : Env T H D ch) (z : ∀ f, 0 ∉ F T.P ch f) : ∀ {ds}, Der T H S G dc r ds →
    derCalls T H dc r ds ⊆ D → Outs T H dc D ch (ds.map (·.out H dc))
  | [], _, _ => nofun
  | x :: ds, d, s => fun a m o => by
    have s := List.append_subset.1 s
    have ih := d.2.outs E z s.2
    refine (List.mem_cons.1 o).elim (fun e => ?_) (ih a m)
    have e := E.c.1 _ m _ (s.1 (.head _)) e
    cases x <;> cases e
    have sx := (List.cons_subset.1 s.1).2
    exact ⟨_, rfl, (List.append_subset.1 sx).1, CStep.good E z ih d.1 sx⟩
theorem cache_sound (E : Env T H D ch) (z : ∀ f, 0 ∉ F T.P ch f) (d : Der T H S G dc r ds) (s : derCalls T H dc r ds ⊆ D)
    {c} (m : .cache c ∈ ds) : (c.cache H).Sound T H D ch :=
  let ⟨_, u, d', k⟩ := d.mem _ m
  (CStep.good E z (d'.outs E z (flat_sub' fun _ q => sub_flat' s (u q))) k fun _ q => sub_flat' s m (.tail _ q)).2
/-- the absence that V8 or a cache shows, for pay and val -/
theorem Der.absent (E : Env T H D ch) (z : ∀ f, 0 ∉ F T.P ch f) (d : Der T H S G dc r ds)
    (s : derCalls T H dc r ds ⊆ D) {x w sp c ℓ} (m : .pay x w sp c ∈ ds) (hl : ℓ ≤ ch.length) (e : x.an = an T H ch ℓ) :
    Absent T H ch x.e w := by
  obtain ⟨ds', u, d', k⟩ := d.mem _ m
  have sx := sub_flat' s m
  simp only [Step.calls, List.cons_append, List.cons_subset, List.append_subset] at sx
  obtain ⟨-, -, s1, s2, s3⟩ := sx
  intro y hy f hf hb
  cases c with
  | none =>
    obtain ⟨q, mq, ok⟩ := k.2.1 y hy f hf hb
    refine E.read q ℓ _ f (fun c a => s2 ?_) hl (z f) ((E.open hl s1 (k.1.1.symm.trans e)).2.1 ▸ ok)
    exact .tail _ (.tail _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, List.mem_append_right _
      (List.mem_flatMap.2 ⟨q, mq, .tail _ a⟩)⟩)))
  | some c =>
    have s3 := sub_flat' s3 (.head _)
    have s3 := List.append_subset.1 s3
    have g := c.1.good E.c (d'.outs E z (flat_sub' fun _ q => sub_flat' s (u q))) k.2.1 s3.1
    obtain ⟨j, hj, q⟩ := (E.lifts hl (fun _ => sub_flat' s3.2) (e ▸ k.2.2.1)).resolve_left g.1
    obtain ⟨f0, le, mf⟩ := k.2.2.2 y hy (hb.trans_lt hf)
    exact (g.2 ⟨j, hj.trans hl, q⟩).2 _ mf f (le.trans hb) hf
end PrunedLedger.M
