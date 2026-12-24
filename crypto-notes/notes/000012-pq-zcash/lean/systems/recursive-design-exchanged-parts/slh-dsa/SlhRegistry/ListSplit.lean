import SlhRegistry.PoolSteps
/-! One linked list of all objects splits into the stamps' list and the caches' list, by the ids that the frames allow. -/
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg)
set_option autoImplicit false
theorem ten_eq {f g : ℕ → Dg} {a b : ℕ → K} : ∀ l : List ℕ, ten (l.flatMap fun o => (f o).l ++ (g o).l ++ [a o, b o]) = l.map fun o => (g o).l ++ [a o, b o]
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (ten_eq l)
theorem sides : ∀ i ∈ ids, ∀ l ∈ kids i, ∀ j ∈ ids, BitVec.ofNat 64 j ∈ l.map (BitVec.ofNat 64) → (j < 5 ↔ i < 5 ∨ i = 10) := by
  intro i m; simp only [ids, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [kids, forall_mem_replicate] <;> first | decide +kernel | (right; decide +kernel)
variable {c : CompiledCircuits.Cfg} {b : ℕ → ByteArray} {d : AdP} {ca : ℕ → Bool} (t : ∀ i ∈ ids, oneOk c b d ca i = true)
include t
attribute [local irreducible] oneOk FrameRows.check kA kT trap kids in
theorem link_cut {x : ℕ × Asg} {l : List (ℕ × Asg)} (r : ∀ y ∈ x :: l, y.1 ∈ ids ∧ RowsS b d.xb y.1 y.2) (k : Link (ob c b d.f true x) (l.map (ob c b d.f true))) {Y : ℕ → Bool} (h : ∀ j, (j < 5 ↔ x.1 < 5 ∨ x.1 = 10) → Y j = true)
    {p} {q : ℕ × Asg → Bool} : Link (ob c b d.f p x) ((l.filter (Y ·.1)).map fun y => ob c b d.f (q y) y) := fun s m => by
  obtain ⟨_, u0, e⟩ := k s m; obtain ⟨y, u, rfl⟩ := mem_map.1 u0
  have a := r x (.head _); have a' := r y (.tail _ u); have f := frame (p := p) (t _ a.1) a.2; have f' := (frame (p := p) (t _ a'.1) a'.2).1.1
  obtain ⟨o, v, z⟩ : ∃ o ∈ (fr c x.1).ks, s[4]? = some ((ob c b d.f p x).σ o 0) := by
    by_cases n : x.1 < 5
    · rw [(FrameRows.fr real_graph ((a.2.of (by omega)).sat (decide_eq_false (by omega))) (f.2.2 n)).2.2] at m; erw [ten_eq] at m; obtain ⟨o, v, rfl⟩ := mem_map.1 m; exact ⟨o, v, rfl⟩
    by_cases n' : x.1 = 14
    · obtain ⟨_, w⟩ := x; cases n'; exact nomatch (congrArg (fun u => s ∈ ten (drop 4 u)) (leafP (p := p) (t _ a.1) a.2).2.2).mp m
    · rw [(f.2.1 (by omega) n').2.2] at m; erw [ten_eq] at m; obtain ⟨o, v, rfl⟩ := mem_map.1 m; exact ⟨o, v, rfl⟩
  have i := f.1.2 o v; rw [e] at z; rw [← (Option.some.inj z :), show (ob c b d.f true y).2 173 = _ from f'] at i
  refine ⟨_, mem_map_of_mem (mem_filter.2 ⟨u, h _ ?_⟩), e⟩
  simp only [ob, fr, getD_eq_getElem?_getD, getElem?_map] at i
  cases g : (kids x.1)[o / 1000 - 1]? <;> rw [g] at i; cases i
  exact sides _ a.1 _ (mem_of_getElem? g) _ a'.1 i
theorem links_cut {Y q : ℕ → Bool} (h : ∀ i j, Y i = true → q i = true → (j < 5 ↔ i < 5 ∨ i = 10) → Y j = true) : ∀ {l : List (ℕ × Asg)}, (∀ y ∈ l, y.1 ∈ ids ∧ RowsS b d.xb y.1 y.2) → Links (l.map (ob c b d.f true)) →
    Links ((l.filter (Y ·.1)).map fun y => ob c b d.f (q y.1) y)
  | [], _, _ => trivial
  | x :: l, r, k => by
    have i := links_cut h (forall_mem_cons.1 r).2 k.2
    rw [filter_cons]; split; swap; exact i
    exact ⟨fun p => link_cut t r (k.1 rfl) fun j => h _ j ‹_› p, i⟩
omit t in
theorem Links.mem : ∀ {l : List Ob} {x}, Links l → x ∈ l → x.1.pub = true → Link x l
  | _ :: _, _, k, .head _, p => fun s m => (k.1 p s m).imp fun _ y => ⟨.tail _ y.1, y.2⟩
  | _ :: _, _, k, .tail _ u, p => fun s m => (Links.mem k.2 u p s m).imp fun _ y => ⟨.tail _ y.1, y.2⟩
omit t in
theorem tied {f} {l : List (ℕ × Asg)} {q : ℕ × Asg → Bool} {st : ℕ × Asg → List (StStep W4)} : LedgerRules.RecursiveRows.RecursiveSoundness.Tied c.nt c.chid (l.map fun x => (ob c b f (q x) x, kn x.1, st x)) := by
  have e : ∀ i, 10 ≤ hn i := fun i => by have := S.ok.1; have := S.ok.2.2.2.2.2.2.2; unfold hn; split_ifs <;> omega
  refine ⟨forall_mem_map.2 fun _ _ => ⟨rfl, rfl, rfl⟩, forall_mem_flatMap.2 (forall_mem_map.2 fun x _ => forall_mem_cons.2 ⟨e _, forall_mem_map.2 (forall_mem_map.2 fun j m => ?_)⟩)⟩
  have m : j < (kids x.1).length := by simpa [ob, fr, FrameRows.Cfg.kids] using m
  simp only [FrameRows.ln, kn, show (1000 * j + 1000) / 1000 - 1 = j by omega, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem m]; exact e _
#print axioms links_cut
end CompiledCircuits.SlhRegistry
