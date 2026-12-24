import ShortCollisions.Runs.Finder

/-!
# The graph of a compression function

`H` has an edge from `u` to `H (u, b)` for every block `b`. An edge is named by its input `(u, b)`, and a walk by its first vertex and
its message.
-/

noncomputable section
namespace ShortCollisions.MD

variable {V Block : Type}

/-- Merkle–Damgård hashing, as an iterated hash. -/
abbrev construction (V Block : Type) : Iterated (V × Block) V V Block V := ⟨fun a => a, Prod.mk, fun v => v⟩

variable (H : V × Block → V) (G : V × Block → Prop)

@[simp] theorem mdHash_nil (u : V) : mdHash H u [] = u := rfl
@[simp] theorem mdHash_cons (u : V) (b : Block) (m : List Block) : mdHash H u (b :: m) = mdHash H (H (u, b)) m := rfl
@[simp] theorem mdHash_append (u : V) (m m' : List Block) : mdHash H u (m ++ m') = mdHash H (mdHash H u m) m' :=
  List.foldl_append

/-- All the edges of the walk from `u` along `m` are in `G`. -/
def IsWalk : V → List Block → Prop
  | _, [] => True
  | u, b :: m => G (u, b) ∧ IsWalk (H (u, b)) m

/-- A walk of at most `j` edges of `G` leads from `u` to `v`. Then `u` is an ancestor of `v`, and `v` a descendant of `u`. -/
def Reaches (j : ℕ) (u v : V) : Prop := ∃ m, m.length ≤ j ∧ IsWalk H G u m ∧ mdHash H u m = v

/-- No edge of `G` ends at `v`. -/
def IsRoot (v : V) : Prop := ∀ x, G x → H x ≠ v

/-- The walks of at most `B` edges of `G` from `u` form a tree, so they contain no ready-made collision. -/
def TreeAt (B : ℕ) (u : V) : Prop :=
  ∀ m m', m.length ≤ B → m'.length ≤ B → IsWalk H G u m → IsWalk H G u m' → mdHash H u m = mdHash H u m' → m = m'

/-- All but `n` of the vertices in `concerned` are *good*: each good vertex is the top of a tree of depth `B`, and no vertex lies in
more than `A` of these trees. -/
def HasTrees [Fintype V] (B : ℕ) (concerned : V → Prop) (A n : ℝ) : Prop := ∃ good : V → Prop,
  (∀ u, good u → TreeAt H G B u) ∧ (∀ v, (count fun u => good u ∧ Reaches H G B u v) ≤ A) ∧
    (count fun u => concerned u ∧ ¬good u) ≤ n

variable {H G} {H' : V × Block → V} {G' : V × Block → Prop} {u v w : V} {m m' : List Block} {i j : ℕ}

@[simp] theorem isWalk_nil : IsWalk H G u [] := trivial

@[simp] theorem isWalk_cons {b : Block} : IsWalk H G u (b :: m) ↔ G (u, b) ∧ IsWalk H G (H (u, b)) m := Iff.rfl

@[simp] theorem isWalk_append : IsWalk H G u (m ++ m') ↔ IsWalk H G u m ∧ IsWalk H G (mdHash H u m) m' := by
  induction m generalizing u with
  | nil => simp
  | cons b m ih => simp [ih, and_assoc]

theorem isWalk_iff : IsWalk H G u m ↔ ∀ x ∈ (construction V Block).walk H u m, G x := by
  induction m generalizing u with
  | nil => simp [Iterated.walk]
  | cons b m ih => rw [Iterated.walk, List.forall_mem_cons, isWalk_cons, ih]

theorem IsWalk.mono (h : IsWalk H G u m) (sub : ∀ x, G x → G' x) : IsWalk H G' u m :=
  isWalk_iff.2 fun x hx => sub x (isWalk_iff.1 h x hx)

theorem IsWalk.congr (h : IsWalk H G u m) (agree : ∀ x, G x → H' x = H x) : IsWalk H' G u m ∧ mdHash H' u m = mdHash H u m := by
  induction m generalizing u with
  | nil => simp
  | cons b m ih => simpa [h.1, agree _ h.1] using ih h.2

theorem Reaches.refl (j : ℕ) (u : V) : Reaches H G j u u := ⟨[], Nat.zero_le j, trivial, rfl⟩

theorem Reaches.edge {x : V × Block} (h : G x) : Reaches H G 1 x.1 (H x) := ⟨[x.2], le_rfl, ⟨h, trivial⟩, rfl⟩

theorem Reaches.trans : Reaches H G i u v → Reaches H G j v w → Reaches H G (i + j) u w := by
  rintro ⟨m, hm, walk, rfl⟩ ⟨m', hm', walk', rfl⟩
  exact ⟨m ++ m', by simp; omega, isWalk_append.2 ⟨walk, walk'⟩, mdHash_append _ _ _ _⟩

theorem Reaches.of_le (h : Reaches H G i u v) (le : i ≤ j) : Reaches H G j u v := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem Reaches.mono (h : Reaches H G j u v) (sub : ∀ x, G x → G' x) : Reaches H G' j u v :=
  h.imp fun _ h => ⟨h.1, h.2.1.mono sub, h.2.2⟩

/-- A descendant is the vertex itself or the head of an edge. -/
theorem Reaches.eq_or_head (h : Reaches H G j u v) : u = v ∨ ∃ x, G x ∧ H x = v := by
  obtain ⟨m, -, walk, ends⟩ := h
  induction m generalizing u with
  | nil => exact .inl ends
  | cons b m ih => exact .inr ((ih walk.2 ends).elim (fun e => ⟨_, walk.1, e⟩) id)

/-! The graph depends on `H` only through the edges of `G`. -/

theorem reaches_congr (agree : ∀ x, G x → H' x = H x) : Reaches H' G = Reaches H G := by
  have one {H H' : V × Block → V} (agree : ∀ x, G x → H' x = H x) {j u v} (h : Reaches H G j u v) : Reaches H' G j u v :=
    h.imp fun _ h => ⟨h.1, (h.2.1.congr agree).1, (h.2.1.congr agree).2.trans h.2.2⟩
  ext j u v
  exact ⟨one fun x hx => (agree x hx).symm, one agree⟩

theorem isRoot_congr (agree : ∀ x, G x → H' x = H x) : IsRoot H' G = IsRoot H G :=
  funext fun _ => propext (forall₂_congr fun x hx => by rw [agree x hx])

theorem treeAt_congr (agree : ∀ x, G x → H' x = H x) : TreeAt H' G = TreeAt H G := by
  have one {H H' : V × Block → V} (agree : ∀ x, G x → H' x = H x) {B u} (h : TreeAt H' G B u) : TreeAt H G B u :=
    fun m m' hm hm' walk walk' e => h m m' hm hm' (walk.congr agree).1 (walk'.congr agree).1
      (by rw [(walk.congr agree).2, (walk'.congr agree).2, e])
  ext B u
  exact ⟨one agree, one fun x hx => (agree x hx).symm⟩

end ShortCollisions.MD
