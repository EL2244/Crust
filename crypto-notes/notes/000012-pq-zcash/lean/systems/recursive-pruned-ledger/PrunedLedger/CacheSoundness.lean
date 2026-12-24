import PrunedLedger.Caches
import Ledger.MintedLocality
/-! Soundness of caches, one step -/
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {dc : Nat} {D : List Call} {ch : Chain}
theorem inj (c : Clean H D) {t t' a a'} (m : (t, a) ∈ D) (m' : (t', a') ∈ D) (e : H t a = H t' a') :
    t = t' ∧ a = a' := Prod.mk.inj (c.1 _ m _ m' e)
theorem nz (c : Clean H D) {t a} (m : (t, a) ∈ D) : H t a ≠ 0 := c.2 _ m
theorem tree_mem (c : Clean H D) {t x π l} (a : climbCalls H t x π ⊆ D) (b : treeCalls H t π.length l ⊆ D)
    (hx : x ≠ 0) (e : climb (H t) x π = tree (H t) π.length l) : x ∈ l := by
  obtain ⟨G, i, g⟩ := transfer c
  rw [← climb_loc (H' := G) fun y m => g y (a m), ← tree_loc (H' := G) fun y m => g y (b m)] at e
  exact List.mem_of_getElem? (tree_climb (fun _ _ e => (i.eq.1 e).2) (fun _ => i.ne) hx π l e)
structure Env (T : Table) (H : Hash Nat) (D : List Call) (ch : Chain) : Prop where
  c : Clean H D
  an : ∀ ℓ ≤ ch.length, (.an, [ep T.P ℓ, rt T.P H (ch.take ℓ), hist T.P H (ch.take ℓ), span T H (ancs T H ch ℓ)]) ∈ D
  lift : ∀ (l : Lift) ℓ, l.calls H ⊆ D → ℓ ≤ ch.length → l.π.length = T.lg + 2 → l.lo ≠ 0 → l.hi H = M.an T H ch ℓ →
    ∃ ℓ' < ℓ, l.lo = M.an T H ch ℓ'
  read : ∀ (r : Read) ℓ q f, r.calls H ⊆ D → ℓ ≤ ch.length → 0 ∉ F T.P ch f →
    r.Ok T.P H q f (hist T.P H (ch.take ℓ)) → q ∉ F T.P ch f
theorem Env.lifts (E : Env T H D ch) {ℓ} (hl : ℓ ≤ ch.length) : ∀ {ls a}, (∀ l ∈ ls, l.calls H ⊆ D) →
    Lifts T H a ls (M.an T H ch ℓ) → a = 0 ∨ ∃ ℓ' ≤ ℓ, a = M.an T H ch ℓ'
  | [], _, _, h => .inr ⟨ℓ, le_rfl, h⟩
  | l :: ls, _, s, ⟨rfl, a, h⟩ => by
    obtain ⟨k, hk, e⟩ := (E.lifts hl (fun l m => s l (.tail _ m)) h).resolve_left (nz E.c (s l (.head _) (.head _)))
    by_cases z : l.lo = 0
    · exact .inl z
    · obtain ⟨j, hj, e⟩ := E.lift l k (s l (.head _)) (hk.trans hl) a z e; exact .inr ⟨j, by omega, e⟩
theorem Env.open (E : Env T H D ch) {ℓ e rt hs sp} (hl : ℓ ≤ ch.length) (m : (Tag.an, [e, rt, hs, sp]) ∈ D)
    (q : H .an [e, rt, hs, sp] = M.an T H ch ℓ) : e = ep T.P ℓ ∧ hs = hist T.P H (ch.take ℓ) ∧ sp = span T H (ancs T H ch ℓ) := by
  have := (inj E.c m (E.an ℓ hl) q).2; simp at this; exact ⟨this.1, this.2.2⟩
theorem trail_inj (c : Clean H D) {ω ω'} : ∀ {f qs qs'}, trailCalls H ω f qs ⊆ D → trailCalls H ω' f qs' ⊆ D →
    qs.length = qs'.length → trail H ω f qs = trail H ω' f qs' → qs = qs'
  | _, [], [], _, _, _, _ => rfl
  | f, q :: qs, q' :: qs', a, b, l, e => by
    have := (inj c (a (.head _)) (b (.head _)) e).2
    simp only [List.cons.injEq] at this
    rw [this.2.1, trail_inj c (fun _ m => a (.tail _ m)) (fun _ m => b (.tail _ m)) (by simpa using l) this.1]
theorem nfs_mem {χ f0 f1 f} (a : f0 ≤ f) (b : f < f1) : (H .nf [χ, f], f) ∈ (nfs H χ f0 f1).zipIdx f0 := by
  rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
  refine ⟨a, ?_⟩
  simp only [nfs, List.getElem?_map]
  rw [List.getElem?_range' (by omega)]; simp; congr 3; omega
def Cache.Good (T : Table) (H : Hash Nat) (D : List Call) (ch : Chain) (c : Cache) : Prop :=
  c.an ≠ 0 ∧ c.Sound T H D ch
/-- every output that opens as a cache is a good cache -/
def Outs (T : Table) (H : Hash Nat) (dc : Nat) (D : List Call) (ch : Chain) (outs : List Nat) : Prop :=
  ∀ a, (Tag.cr, a) ∈ D → H .cr a ∈ outs → ∃ c : Cache, a = c.args H dc ∧ c.calls H dc ⊆ D ∧ c.Good T H D ch
theorem Fact.eq (c : Clean H D) {x y : Fact} (a : x.calls ⊆ D) (b : y.calls ⊆ D) (e : x.word H = y.word H) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd e (nz c (a (.head _))) | exact absurd e.symm (nz c (b (.head _))) |
    (have := inj c (a (.head _)) (b (.head _)) e; simp_all)
theorem Child.good (c : Clean H D) {outs} (O : Outs T H dc D ch outs) {o : Child} (k : o.Ok H dc outs)
    (s : o.calls H ⊆ D) : Cache.Good T H D ch ⟨o.lo, o.an, o.facts⟩ := by
  obtain ⟨C, e, cs, g⟩ := O _ (s (.head _)) k.1
  simp only [Cache.args, List.cons.injEq] at e
  obtain ⟨e1, e2, e3, -⟩ := e
  refine ⟨e2 ▸ g.1, fun h => ⟨e1 ▸ (g.2 (e2 ▸ h)).1, List.forall_mem_map.2 fun x m => ?_⟩⟩
  have sx : x.1.calls ++ climbCalls H .ct (x.1.word H) x.2 ⊆ D := fun y a => s (.tail _ (List.mem_flatMap.2 ⟨x, m, a⟩))
  rw [List.append_subset] at sx
  by_cases z : x.1.word H = 0
  · rw [Fact.eq c (y := .zero) sx.1 nofun z]; trivial
  obtain ⟨l, q⟩ := k.2 x m
  obtain ⟨y, my, q⟩ := List.mem_map.1 (tree_mem c sx.2 (l := C.facts.map (·.word H))
    (fun y a => cs (List.mem_append_left _ (.tail _ (l ▸ a)))) z (by rw [l, q, e3]))
  rw [← Fact.eq c (fun z a => cs (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, my, a⟩))) sx.1 q]
  exact (g.2 (e2 ▸ h)).2 y my
theorem CStep.good (E : Env T H D ch) (z : ∀ f, 0 ∉ F T.P ch f) {outs} (O : Outs T H dc D ch outs) {s : CStep}
    (k : s.Ok T H dc outs) (sub : s.calls H dc ⊆ D) : (s.cache H).Good T H D ch := by
  replace sub := (List.append_subset.1 sub).2
  cases s with
  | read lo e rt hs sp ls fs =>
    simp only [List.cons_append, List.cons_subset, List.append_subset] at sub
    obtain ⟨s1, s2, s3⟩ := sub
    refine ⟨nz E.c s1, fun ⟨ℓ, hl, q⟩ => ⟨(E.lifts hl (fun l m _ a => s2 (List.mem_flatMap.2 ⟨l, m, a⟩))
      (q ▸ k.1)).imp_right fun ⟨j, a, b⟩ => ⟨j, a.trans hl, b⟩, List.forall_mem_map.2 fun x m => ?_⟩⟩
    obtain ⟨-, rfl, -⟩ := E.open hl s1 q
    have sx := List.append_subset.1 fun y a => s3 (List.mem_flatMap.2 ⟨x, m, a⟩)
    have w : ∀ f0, Sweep T H f0 e _ x.2.2 → ∀ y ∈ (x.2.2.map (·.1)).zipIdx f0, y.1 ∉ F T.P ch y.2 := fun f0 w y my => by
      rw [List.zipIdx_map] at my
      obtain ⟨y, m2, rfl⟩ := List.mem_map.1 my
      exact E.read _ ℓ _ _ (fun _ a => sx.2 (List.mem_flatMap.2 ⟨_, List.fst_mem_of_mem_zipIdx m2, a⟩)) hl (z _) (w.2 y m2)
    have := k.2 x m
    obtain ⟨_ | _ | _, st, l⟩ := x
    · trivial
    · obtain ⟨rfl, a, b⟩ := this; exact fun f p q => w _ a (_, f) (b ▸ nfs_mem p q)
    · obtain ⟨rfl, a, b⟩ := this; exact ⟨st, _, by simpa using a.1, b, sx.1, w _ a⟩
  | bind o fs =>
    rw [List.append_subset] at sub
    have g := o.good E.c O k.1 sub.1
    refine ⟨g.1, fun h => ⟨(g.2 h).1, List.forall_mem_map.2 fun x m => ?_⟩⟩
    have sx := fun y a => sub.2 (List.mem_flatMap.2 ⟨x, m, (a : y ∈ _)⟩)
    rcases k.2 x m with a | a | a
    · rw [a]; trivial
    · exact (g.2 h).2 _ a
    obtain ⟨_ | ⟨f0, f1, χ⟩ | _, st⟩ := x <;> try exact a.elim
    obtain ⟨st', qs, l, e, s, w⟩ := (g.2 h).2 _ a
    obtain rfl := trail_inj E.c (fun y a => sx y a) s (by simp [nfs]; omega) e
    exact fun f p q => w (_, f) (nfs_mem p q)
  | update new old lo fs =>
    rw [List.append_subset] at sub
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    have g := new.good E.c O k1 sub.1; have g' := old.good E.c O k2 sub.2
    refine ⟨g.1, fun h => ?_⟩
    have a := g.2 h
    have b := g'.2 (k3.elim (fun e => (a.1.resolve_left fun z => g'.1 (e.trans z)).imp fun _ q => ⟨q.1, e.trans q.2⟩)
      fun e => h.imp fun _ q => ⟨q.1, e.trans q.2⟩)
    refine ⟨k4.elim (fun e => .inr (h.imp fun _ q => ⟨q.1, e.trans q.2⟩)) fun e => e ▸ b.1, fun x m => ?_⟩
    rcases k5 x m with rfl | q | q | ⟨u, mu, v, mv, q⟩
    exacts [trivial, a.2 x q, b.2 x q, by
      cases u <;> cases v <;> try exact q.elim
      obtain ⟨rfl, le, rfl⟩ := q
      exact fun f p q => (Nat.lt_or_ge f _).elim (b.2 _ mu f p) fun r => a.2 _ mv f (le.trans r) q]
end PrunedLedger.M
