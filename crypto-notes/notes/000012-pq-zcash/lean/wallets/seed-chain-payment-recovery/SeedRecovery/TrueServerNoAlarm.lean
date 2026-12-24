import SeedRecovery.ReaderSync
/-! A true server raises no alarm, under any junk and any snapshot; two trips and the replay pass move the cursor to the end of the feed. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet.Rdr
open List Ver
variable {W κ φ α : Type} [DecidableEq W] [DecidableEq κ] (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W) (au vr : W) (I : Rdr W κ φ α)
/-- the classes chosen by sel and not yet held -/
def plan (s : Cache W κ) (fs : List φ) (sel : φ → κ → Bool) : List (Nat × κ) :=
  (fs.zipIdx.flatMap fun y => ((I.list y.1).filter fun c => sel y.1 c && !I.has s.held (y.1, s.k + y.2) c).map (y.2, ·)).dedup
/-- one pass; srv: the server's answers to a class -/
def sync (s : Cache W κ) (fs : List φ) (srv : Nat × κ → List α) : Option (Cache W κ) := do
  let go (s : Cache W κ) (sel) := I.trip s fs ((I.plan s fs sel).map fun q => (q.1, q.2, srv q)) []
  let s1 ← go s I.pd; let s2 ← go s1 (I.need (I.keys o P X au vr s1 fs)); I.close o P Hs X au vr s2 fs
variable (ch : List (List (Body W))) (rt : Nat → W) (cut : Nat → Rw W → κ) (okF : φ → Prop) (okA : φ → α → Prop)
def cls (k : Nat) (q : Nat × κ) : List (Rw W) := (I.unit o X ch (k + q.1)).filter (cut (k + q.1) · == q.2)
/-- a true server above (k, R): feeds pass under roots of the chain, ans opens to each row -/
structure Srv (k : Nat) (R : W) (fs : List φ) (ans : Rw W → α) : Prop where
  chain : I.chain k R fs = true
  ok : ∀ f ∈ fs, okF f ∧ (∃ n, I.root f = rt n) ∧ ∀ ρ ∈ X.rows o ch, okA f (ans ρ)
  one : ∀ a ∈ X.rows o ch, ∀ b ∈ X.rows o ch, a.A = b.A → a = b   -- a row is fixed by its A
  opn : ∀ j f, fs[j]? = some f → ∀ ρ ∈ I.unit o X ch (k + j), I.opn (k + j) f (ans ρ) = some ρ
variable {o P Hs X au vr I ch rt cut okF okA} {s s' : Cache W κ} {fs : List φ} {ans : Rw W → α}
theorem mapM_of {α β δ} {f : β → Option δ} {g : α → β} {h : α → δ} : ∀ {l : List α}, (∀ x ∈ l, f (g x) = some (h x)) → (l.map g).mapM f = some (l.map h)
  | [], _ => rfl
  | a :: l, e => by simp only [map_cons, mapM_cons, e a (.head _), mapM_of fun x m => e x (.tail _ m)]; rfl
theorem unit_eq {ρ a b} (x : ρ ∈ I.unit o X ch a) (y : ρ ∈ I.unit o X ch b) : a = b := by
  have x := (mem_unit.1 x).2; have y := (mem_unit.1 y).2
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Nat.mul_le_mul_right I.u (Nat.add_one_le_of_lt h); omega
  · exact h
  · have := Nat.mul_le_mul_right I.u (Nat.add_one_le_of_lt h); omega
theorem pl_inj {a b} (x : a ∈ X.rows o ch) (y : b ∈ X.rows o ch) (e : a.pl = b.pl) : a = b :=
  (tri rows_sorted a x b y).resolve_right fun h => by simp only [Rw.pl, Prod.mk.injEq] at e; unfold Rw.lt at h; omega
theorem mem_us {k y} : y ∈ fs.zipIdx k ↔ ∃ j, fs[j]? = some y.1 ∧ y.2 = k + j := by
  simp only [mem_iff_getElem?, getElem?_zipIdx, Option.map_eq_some_iff]
  exact exists_congr fun j => ⟨fun ⟨_, a, b⟩ => by subst b; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [← b]⟩⟩
theorem fold_k : ∀ {fs : List φ} {s : Cache W κ}, (fs.foldl (I.adv o P Hs X au vr) s).k = s.k + fs.length
  | [], _ => rfl | _ :: _, _ => by rw [foldl_cons, fold_k, length_cons]; simp only [adv]; omega
theorem fold_R : ∀ {fs : List φ} {s : Cache W κ}, (∃ h, s.R = rt h) → (∀ f ∈ fs, ∃ h, I.root f = rt h) → ∃ h, (fs.foldl (I.adv o P Hs X au vr) s).R = rt h
  | [], _, a, _ => a | f :: r, s, _, b => fold_R (fs := r) (s := I.adv o P Hs X au vr s f) (b f (.head _)) fun g m => b g (.tail _ m)
variable (J : I.Index o X vr ch rt cut okF okA) (v : I.Inv o P Hs X au vr ch rt cut s) (S : I.Srv o X ch rt okF okA s.k s.R fs ans)
include J S
theorem Srv.tru {j f} (e : fs[j]? = some f) : (∃ n, I.root f = rt n) ∧ I.Tru o X vr ch cut okA (s.k + j) f :=
  let ⟨_, t⟩ := chain_test S.chain (f, s.k + j) (mem_us.2 ⟨j, e, rfl⟩); let ⟨a, ⟨n, r⟩, _⟩ := S.ok f (mem_of_getElem? e); ⟨⟨n, r⟩, (J.test _ _ _ _ a t r).2.2⟩
theorem Srv.slot {j f ρ} (e : fs[j]? = some f) (m : ρ ∈ I.unit o X ch (s.k + j)) : I.slot (f, s.k + j) (cut (s.k + j) ρ) (ans ρ) = some ρ := by
  have T := (S.tru J e).2
  simp [Rdr.slot, S.opn j f e ρ m, (T.mt ρ m _ (T.list.symm.subset (mem_map_of_mem m))).2 rfl, (mem_unit.1 m).2]
include v
/-- any distinct classes not held, and pads off them: no alarm -/
theorem Srv.trip {cs : List (Nat × κ)} {ps : List (Nat × Rw W)} (nd : cs.Nodup) (hc : ∀ q ∈ cs, ∃ f, fs[q.1]? = some f ∧ q.2 ∈ I.list f ∧ I.has s.held (f, s.k + q.1) q.2 = false)
    (np : ps.Nodup) (hp : ∀ p ∈ ps, ∃ f, fs[p.1]? = some f ∧ p.2 ∈ I.unit o X ch (s.k + p.1) ∧ (p.1, cut (s.k + p.1) p.2) ∉ cs ∧ I.has s.held (f, s.k + p.1) (cut (s.k + p.1) p.2) = false) :
    I.trip s fs (cs.map fun q => (q.1, q.2, (I.cls o X ch cut s.k q).map ans)) (ps.map fun p => (p.1, cut (s.k + p.1) p.2, ans p.2)) =
      some { s with held := cs.map (fun q => ⟨s.k + q.1, (fs[q.1]?.map I.root).getD s.R, q.2, I.cls o X ch cut s.k q⟩) ++ s.held } := by
  have mc : ∀ {q ρ}, ρ ∈ I.cls o X ch cut s.k q ↔ ρ ∈ I.unit o X ch (s.k + q.1) ∧ cut (s.k + q.1) ρ = q.2 := by simp [cls]
  have a := mapM_of (f := I.ask (fs.zipIdx s.k)) (g := fun q => (q.1, q.2, (I.cls o X ch cut s.k q).map ans))
    (h := fun q => ⟨s.k + q.1, (fs[q.1]?.map I.root).getD s.R, q.2, I.cls o X ch cut s.k q⟩) (l := cs) fun q m => by
      obtain ⟨f, e, l, _⟩ := hc q m
      have u := mapM_of (f := I.slot (f, s.k + q.1) q.2) (g := ans) (h := id) (l := I.cls o X ch cut s.k q) fun ρ m => (mc.1 m).2 ▸ S.slot J e (mc.1 m).1
      have w : (I.cls o X ch cut s.k q).length = (I.list f).count q.2 := by
        rw [(S.tru J e).2.list.count_eq, count_eq_countP, countP_map, countP_eq_length_filter]; rfl
      simp [ask, getElem?_zipIdx, e, u, l, w, -mapM_map, guard]
  have b := mapM_of (f := fun q : Nat × κ × α => (fs.zipIdx s.k)[q.1]?.bind (I.slot · q.2.1 q.2.2)) (g := fun p => (p.1, cut (s.k + p.1) p.2, ans p.2)) (h := (·.2)) (l := ps) fun p m => by
    obtain ⟨f, e, l, _⟩ := hp p m; simp [getElem?_zipIdx, e, S.slot J e l]
  have c : ∀ ρ ∈ cs.flatMap (I.cls o X ch cut s.k) ++ ps.map (·.2), ∃ j f, fs[j]? = some f ∧ ρ ∈ I.unit o X ch (s.k + j) ∧ I.has s.held (f, s.k + j) (cut (s.k + j) ρ) = false :=
    forall_mem_append.2 ⟨fun ρ m => let ⟨q, x, y⟩ := mem_flatMap.1 m; let ⟨f, e, _, n⟩ := hc q x; ⟨_, f, e, (mc.1 y).1, (mc.1 y).2 ▸ n⟩,
      forall_mem_map.2 fun p m => let ⟨f, e, l, _, n⟩ := hp p m; ⟨_, f, e, l, n⟩⟩
  have d : (cs.flatMap (I.cls o X ch cut s.k) ++ ps.map (·.2)).Nodup := by
    refine nodup_append.2 ⟨nodup_flatMap.2 ⟨fun q _ => ((rows_sorted.filter _).filter _).imp fun h e => ?a, nd.imp fun n ρ x y => n ?b⟩, np.map_on fun p x p' y e => ?c, fun ρ x _ y e => ?d⟩
    case a => subst e; unfold Rw.lt at h; omega
    case b => have x := mc.1 x; have y := mc.1 y; have := Nat.add_left_cancel (unit_eq x.1 y.1); exact Prod.ext this (by rw [← x.2, ← y.2, this])
    case c => obtain ⟨_, _, x, _⟩ := hp p x; obtain ⟨_, _, y, _⟩ := hp p' y; exact Prod.ext (Nat.add_left_cancel (unit_eq x (e ▸ y))) e
    case d =>
      obtain ⟨q, mq, x⟩ := mem_flatMap.1 x; obtain ⟨p, mp, rfl⟩ := mem_map.1 y; obtain ⟨_, _, y, n, _⟩ := hp p mp
      subst e; have x := mc.1 x; rw [← Nat.add_left_cancel (unit_eq x.1 y), x.2] at n; exact n mq
  have r := fun ρ m => let ⟨_, _, _, u, _⟩ := c ρ m; (mem_unit.1 u).1
  have g : ∀ ρ ∈ (fs.zipIdx s.k).flatMap (I.live s.held), ρ.A ∉ (cs.flatMap (I.cls o X ch cut s.k) ++ ps.map (·.2)).map (·.A) := fun ρ m n => by
    obtain ⟨⟨f, _⟩, my, m⟩ := mem_flatMap.1 m; obtain ⟨j, e, rfl⟩ := mem_us.1 my; obtain ⟨_, t⟩ := (S.tru J e).1
    obtain ⟨x, y⟩ := (v.live J t).1 m; obtain ⟨ρ', n, q⟩ := mem_map.1 n
    cases S.one _ (r _ n) _ (mem_unit.1 x).1 q
    obtain ⟨_, _, e', x', y'⟩ := c _ n; cases Nat.add_left_cancel (unit_eq x x'); cases e.symm.trans e'; simp [y] at y'
  have d := d.map_on fun x p y q => S.one _ (r x p) _ (r y q)
  simp only [Rdr.trip, a, b, Option.bind_eq_bind, Option.bind_some, flatMap_map, S.chain, d, guard]
  rw [ite_eq_left (by simp only [decide_true, Bool.true_and, Bool.or_eq_true, all_eq_true]; exact .inr fun ρ m => by simpa only [Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] using g ρ m)]; rfl
theorem Srv.go (sel) : ∃ H, I.trip s fs ((I.plan s fs sel).map fun q => (q.1, q.2, (I.cls o X ch cut s.k q).map ans)) [] = some { s with held := H } ∧
    I.Inv o P Hs X au vr ch rt cut { s with held := H } ∧ ∀ y ∈ fs.zipIdx s.k, ∀ c ∈ I.list y.1, sel y.1 c = true → I.has H y c = true := by
  have mp : ∀ {q}, q ∈ I.plan s fs sel ↔ ∃ f, fs[q.1]? = some f ∧ q.2 ∈ I.list f ∧ sel f q.2 = true ∧ I.has s.held (f, s.k + q.1) q.2 = false := by
    simp only [plan, mem_dedup, mem_flatMap, mem_map, mem_filter, mem_zipIdx_iff_getElem?, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨fun ⟨y, a, _, b, e⟩ => by subst e; exact ⟨_, a, b⟩, fun ⟨f, a, b⟩ => ⟨(f, _), a, _, b, rfl⟩⟩
  have e := S.trip J v (ps := []) (nodup_dedup _) (fun q m => let ⟨f, a, b, _, c⟩ := mp.1 m; ⟨f, a, b, c⟩) .nil nofun
  refine ⟨_, e, v.trip J (fun f m => ⟨(S.ok f m).1, forall_mem_map.2 fun q _ => forall_mem_map.2 fun ρ u => (S.ok f m).2.2 ρ (mem_unit.1 (mem_filter.1 u).1).1⟩) e, fun ⟨f, _⟩ m c l q => ?_⟩
  obtain ⟨j, a, rfl⟩ := mem_us.1 m
  cases h : I.has s.held (f, s.k + j) c <;> simp only [has, any_eq_true, mem_on J, mem_append, beq_iff_eq]
  · exact ⟨_, ⟨.inl (mem_map_of_mem (a := (j, c)) (mp.2 ⟨f, a, l, q, h⟩)), rfl, by simp [show fs[j]? = some f from a]⟩, rfl⟩
  · simp only [has, any_eq_true, mem_on J, beq_iff_eq] at h; obtain ⟨h, x, y⟩ := h; exact ⟨h, ⟨.inr x.1, x.2⟩, y⟩
/-- From any snapshot, on true feeds and answers, trip 1, trip 2 and the replay pass succeed and the cursor moves to the end of the feed; if the starting root is a chain root, the log is the record of the chain up to the cursor. -/
theorem Srv.sync : ∃ s', I.sync o P Hs X au vr s fs (fun q => (I.cls o X ch cut s.k q).map ans) = some s' ∧ s'.k = s.k + fs.length ∧
    ((∃ h, s.R = rt h) → s'.log = X.Rec o P Hs au vr (ch.take (s'.k * I.u))) := by
  obtain ⟨H1, e1, v1, h1⟩ := S.go J v I.pd
  obtain ⟨H2, e2, v2, h2⟩ := Srv.go J v1 S (I.need (I.keys o P X au vr { s with held := H1 } fs))
  have k : I.keys o P X au vr { s with held := H2 } fs ⊆ I.keys o P X au vr { s with held := H1 } fs := fun x m => mem_append.2 ((mem_append.1 m).imp_right fun m => by
    obtain ⟨c, m, e⟩ := mem_filterMap.1 m; obtain ⟨ρ, m, u⟩ := mem_flatMap.1 m; obtain ⟨y, my, m⟩ := mem_flatMap.1 m
    obtain ⟨j, a, b⟩ := mem_us.1 my; obtain ⟨⟨_, t⟩, T⟩ := S.tru J a; have x := ((v2.live J t).1 m).1; rw [← show y.2 = s.k + j from b] at T
    exact mem_filterMap.2 ⟨c, mem_flatMap.2 ⟨ρ, mem_flatMap.2 ⟨y, my, (v1.live J t).2 ⟨x, h1 y my _ (T.list.symm.subset (mem_map_of_mem x)) ((T.pass ρ x).1 (fat_mem u).1)⟩⟩, u⟩, e⟩)
  suffices e3 : I.close o P Hs X au vr { s with held := H2 } fs = some (fs.foldl (I.adv o P Hs X au vr) { s with held := H2 }) by
    have v3 := v2.close J (fun f m => (S.ok f m).1) e3
    refine ⟨fs.foldl (I.adv o P Hs X au vr) { s with held := H2 }, ?_, fold_k, fun r => (fold_R (s := { s with held := H2 }) r fun f m => (S.ok f m).2.1).elim
      fun h r => (cut_self v3.lt).symm.trans ((v3.ok _ (.head _)).2 h r)⟩
    simp only [Rdr.sync, e1, Option.bind_eq_bind, Option.bind_some]; erw [e2]; exact e3
  refine ite_eq_left ?_
  simp only [S.chain, Bool.true_and, all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine fun y m c l => (Bool.eq_false_or_eq_true _).symm.imp_right fun q => h2 y m c l ?_
  simp only [need, Bool.or_eq_true, any_eq_true] at q ⊢; exact q.imp_right fun ⟨x, a, b⟩ => ⟨x, k a, b⟩
omit J S v in
/-- a pass is three writes of Reach -/
theorem Reach.sync {k0 R0 srv} (r : I.Reach o P Hs X au vr okF okA k0 R0 s) (ok : ∀ f ∈ fs, okF f ∧ ∀ q, ∀ a ∈ srv q, okA f a)
    (e : I.sync o P Hs X au vr s fs srv = some s') : I.Reach o P Hs X au vr okF okA k0 R0 s' := by
  simp only [Rdr.sync, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, a, _, b, c⟩ := e
  have g := fun l f m => (ok f m).imp_right fun h => (forall_mem_map (l := l) (f := fun q : Nat × κ => (q.1, q.2, srv q)) (P := fun q => ∀ a ∈ q.2.2, okA f a)).2 fun q _ => h q
  exact .close (.trip (.trip r (g _) a) (g _) b) (fun f m => (ok f m).1) c
end LedgerRules.ChainCircuits.SeedWallet.Rdr
#print axioms LedgerRules.ChainCircuits.SeedWallet.Rdr.Srv.trip
#print axioms LedgerRules.ChainCircuits.SeedWallet.Rdr.Srv.sync
