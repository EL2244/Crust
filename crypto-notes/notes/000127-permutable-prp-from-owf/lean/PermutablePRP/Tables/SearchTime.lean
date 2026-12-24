import PermutablePRP.Tables.Search
import Shared.Complexity.Classes.OracleCalculus

/-!
# The search takes polynomial time

`OTime e f O` is the shared library's notion that `f a` is computed from the input `e a` in polynomial time with the oracle
`O a`, and `BTime` says that a number is computed in binary. The oracle will later supply the coins. If it lets us compute the
choices of a rule, then it lets us compute the rule's counts, its permutation and the inverse.
-/

noncomputable section
namespace PermutablePRP
open Complexity

variable {α α' Q A γ : Type} [Coded Q] [Coded A] [Coded γ] {e : α → Tree} {e' : α' → Tree} {O : α → Q → A} {N : α → ℕ}
  {rule : α → Rule} {u v w : α → Word}

/-! ## Loops along a string -/

section Loops
variable {state : α → Word → γ} {P : α → γ → Prop} (small : SmallIf e P) (invariant : ∀ a u, u <:+ w a → P a (state a u))
  (start : PTime e fun a => state a [])
include small invariant start

/-- A loop that discovers the string `w` one bit at a time, and keeps a small state for the part that it knows. -/
theorem otime_discover (length : PTime e fun a => (w a).length)
    (step : ∀ {α' : Type} {e' : α' → Tree} (φ : α' → α) (b : α' → Bool) (u : α' → Word), (∀ c, b c :: u c <:+ w (φ c)) →
      (PTree e' fun c => e (φ c)) → PTime e' u → (PTime e' fun c => state (φ c) (u c)) →
      OTime e' (fun c => (b c, state (φ c) (b c :: u c))) fun c => O (φ c)) :
    OTime e (fun a => (w a, state a (w a))) O := by
  let part (a : α) (i : ℕ) : Word := (w a).drop ((w a).length - i)
  obtain ⟨bound, polynomial, le⟩ := (SmallIf.length_le (β := fun _ => Bool) length.pbound (.const _)).prod small
  refine (OTime.trajectory (σ := fun a i => (part a i, state a (part a i))) length
    (((PTime.const []).pair start).congr (by simp [part])) polynomial
    (fun a i _ => le a _ ⟨by simp [part], invariant a _ (List.drop_suffix ..)⟩) ?_).congr (by simp [part])
  have next (p : Σ a, Fin (w a).length) : ∃ b, part p.1 (p.2 + 1) = b :: part p.1 p.2 :=
    ⟨_, (List.drop_eq_getElem_cons (by omega)).trans (congrArg (_ :: List.drop · _) (by omega))⟩
  choose b next using next
  let code (p : Σ a, Fin (w a).length) := enc ((e p.1, p.2.val), part p.1 p.2, state p.1 (part p.1 p.2))
  have hu : PTime code fun p => part p.1 p.2 := PTree.self.snd.fst
  exact ((step (e' := code) Sigma.fst b _ (fun p => next p ▸ List.drop_suffix ..) PTree.self.fst.fst hu
    PTree.self.snd.snd).apply (fun p y => (y.1 :: part p.1 p.2, y.2))
      ((PTime.var.fst.cons hu.weaken).pair PTime.var.snd)).congr fun p => by rw [next]

/-- The same for a string that is known in advance. -/
theorem otime_along (hw : PTime e w)
    (step : ∀ {α' : Type} {e' : α' → Tree} (φ : α' → α) (b : α' → Bool) (u : α' → Word), (∀ c, b c :: u c <:+ w (φ c)) →
      (PTree e' fun c => e (φ c)) → PTime e' u → (PTime e' fun c => state (φ c) (u c)) →
      OTime e' (fun c => state (φ c) (b c :: u c)) fun c => O (φ c)) :
    OTime e (fun a => state a (w a)) O := by
  refine (otime_discover small invariant start hw.length fun {_ e'} φ b u suffix hφ hu hs => ?_).apply fun _ y => y.2
  have hw := hw.pull φ hφ
  have hb : PTime e' b := .congr (f := fun c => (w (φ c)).reverse.getD (u c).length false) (by ptime) fun c => by
    obtain ⟨t, ht⟩ := suffix c
    simp [← ht]
  exact hb.oTime.pair (step φ b u suffix hφ hu hs)

end Loops

/-! ## The tables drawn -/

/-- Few tables take little space, since their entries are at most `N`. -/
theorem small_tablesOn (rule : α → Rule) (hN : BTime e N) : SmallIf e fun a (drawn : Drawn) =>
    ∃ x y : Word, x.length ≤ width (N a) ∧ y.length ≤ width (N a) ∧ ∃ l, l <:+ around x y ∧ drawn = (rule a).tablesOn (N a) l := by
  have hn : PBound e fun a => width (N a) := PTime.pbound (by polytime)
  have words := SmallIf.length_le (β := fun _ => Bool) hn (.const _)
  have entry := SmallIf.le_binary hN
  have tables : SmallIf e fun a (T : Table) => ∀ i j, T.entry i j ≤ N a :=
    let ⟨b, hb, le⟩ := entry.prod (entry.prod (entry.prod entry))
    ⟨b, hb, fun a T h => le a (⟨T.t₀₀⟩, ⟨T.t₀₁⟩, ⟨T.t₁₀⟩, ⟨T.t₁₁⟩) ⟨h false false, h false true, h true false, h true true⟩⟩
  refine (SmallIf.list (hn.mul hn) ((words.prod words).prod tables)).mono ?_
  rintro a _ ⟨x, y, hx, hy, l, hl, rfl⟩
  refine ⟨by simpa [Rule.tablesOn] using hl.length_le.trans ((length_around x y).trans_le (Nat.mul_le_mul hx hy)),
    List.forall_mem_map.2 fun r hr => ?_⟩
  have ⟨hu, hv⟩ := mem_rects.1 (mem_rects_of_mem_around (hl.subset hr) hx hy)
  exact ⟨⟨hu.le, hv.le⟩, fun i j => (entry_tableAt ..).trans_le ((rule a).consistent_counts.le hu hv)⟩

@[ptime] theorem btime_known {drawn : α → Drawn} (hN : BTime e N) (hd : PTime e drawn) (hu : PTime e u) (hv : PTime e v) :
    BTime e fun a => known (N a) (drawn a) (u a) (v a) := by
  unfold known Table.entry
  simp only [Bool.cond_eq_ite]
  polytime

/-- The choices of the rule are computed in polynomial time with the oracle. -/
def Rule.Computed (e : α → Tree) (rule : α → Rule) (O : α → Q → A) : Prop :=
  OTime (ext e fun _ => Rect × Margins) (fun p => Binary.mk (rule p.1 p.2.1 p.2.2)) fun p => O p.1

namespace Rule.Computed

theorem pull (h : Computed e rule O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Computed e' (fun a => rule (φ a)) fun a => O (φ a) :=
  OTime.pull h (fun p : Σ _ : α', Rect × Margins => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => Rect × Margins)

theorem transpose (h : Computed e rule O) : Computed e (fun a => (rule a).transpose) O :=
  OTime.pull h (fun p : Σ _ : α, Rect × Margins => ⟨p.1, (p.2.1.2, p.2.1.1), p.2.2.s₀, p.2.2.s₁, p.2.2.r₀, p.2.2.r₁⟩)
    (.ext_mk ptree_ext (by dsimp only; polytime))

theorem draw (h : Computed e rule O) (hN : BTime e N) {r : α → Rect} {drawn : α → Drawn} (hr : PTime e r) (hd : PTime e drawn) :
    OTime e (fun a => (rule a).draw (N a) (r a) (drawn a)) O := by
  obtain ⟨m, hm, eq⟩ : ∃ m : α → Margins, PTime e m ∧ ∀ a, marginsAt (known (N a) (drawn a)) (r a) = m a :=
    ⟨fun a => marginsAt (known (N a) (drawn a)) (r a), by polytime, fun _ => rfl⟩
  simp only [Rule.draw, eq]
  exact (OTime.pull h (fun a => ⟨a, r a, m a⟩) (hr.pair hm).ptree_ext).apply
    (fun a z => (r a, (m a).table z.val) :: drawn a) (by polytime)

theorem strips (h : Computed e rule O) (hN : BTime e N) (hu : PTime e u) (hv : PTime e v)
    (lu : ∀ a, (u a).length ≤ width (N a)) (lv : ∀ a, (v a).length < width (N a))
    (before : PTime e fun a => (rule a).tablesOn (N a) (around (u a) (v a))) :
    OTime e (fun a => (rule a).tablesOn (N a) (strips (u a) (v a) ++ around (u a) (v a))) O := by
  refine otime_along (state := fun a t => (rule a).tablesOn (N a) (PermutablePRP.strips t (v a) ++ around (u a) (v a)))
    (small_tablesOn rule hN) (fun a t ht => ⟨u a, false :: v a, lu a, lv a, _, ?_, rfl⟩) before hu
    fun φ b t suffix hφ ht hs => ((h.pull φ hφ).draw (PTime.pull hN φ hφ) (ht.pair (hv.pull φ hφ)) hs).congr fun c => ?_
  · obtain ⟨l, hl⟩ := (prefixes_suffix ht).map fun t => (t, v a)
    rw [around_cons]
    exact ⟨l, (List.append_assoc ..).symm.trans (congrArg (· ++ _) hl)⟩
  · rw [← draw_strips _ (suffix c), ← draw_strips _ ((List.suffix_cons ..).trans (suffix c)), strips_cons, List.foldr_cons]

/-- The count of any rectangle. -/
theorem counts (h : Computed e rule O) (hN : BTime e N) (hu : PTime e u) (hv : PTime e v)
    (lu : ∀ a, (u a).length ≤ width (N a)) (lv : ∀ a, (v a).length ≤ width (N a)) :
    OTime e (fun a => Binary.mk ((rule a).counts (N a) (u a) (v a))) O := by
  have drawn := otime_along (O := O) (state := fun a t => (rule a).tablesOn (N a) (around (u a) t)) (small_tablesOn rule hN)
    (fun a t (ht : t <:+ v a) => ⟨u a, t, lu a, ht.length_le.trans (lv a), _, List.suffix_rfl, rfl⟩) (.const ([] : Drawn)) hv
    fun φ b t suffix hφ ht hs => ((h.pull φ hφ).strips (PTime.pull hN φ hφ) (hu.pull φ hφ) ht (fun _ => lu _)
      (fun c => (suffix c).length_le.trans (lv _)) hs).congr fun _ => by rw [around_cons]
  exact (drawn.apply fun a drawn => Binary.mk (known (N a) drawn (u a) (v a))).congr fun a => by rw [known_around]

/-- The permutation. -/
theorem perm (h : Computed e rule O) (hN : BTime e N) {x : ∀ a, Fin (N a)} (hx : BTime e fun a => (x a).val) :
    OTime e (fun a => Binary.mk ((rule a).perm (N a) (x a)).val) O := by
  have row := ptime_word hN hx
  refine ((otime_discover (w := fun a => word ((rule a).perm (N a) (x a)))
    (state := fun a t => (rule a).tablesOn (N a) (around (word (x a)) t)) (small_tablesOn rule hN)
    (fun a t ht => ⟨word (x a), t, by simp, by simpa using ht.length_le, _, List.suffix_rfl, rfl⟩) (.const ([] : Drawn))
    (row.length.congr (by simp)) fun φ b t suffix hφ ht hs => ?_).apply fun _ y => Binary.mk (number y.1)).congr (by simp)
  have hN : BTime _ fun c => N (φ c) := PTime.pull hN φ hφ
  have row := row.pull φ hφ
  refine (((h.pull φ hφ).strips hN row ht (by simp) (fun c => by simpa using (suffix c).length_le) hs).apply
    (fun c drawn => (decide (known (N (φ c)) drawn (word (x (φ c))) (true :: t c) = 1), drawn)) (by polytime)).congr fun c => ?_
  rw [read_bit _ (suffix c), around_cons]

/-- Its inverse. -/
theorem perm_symm (h : Computed e rule O) (hN : BTime e N) {y : ∀ a, Fin (N a)} (hy : BTime e fun a => (y a).val) :
    OTime e (fun a => Binary.mk (((rule a).perm (N a)).symm (y a)).val) O := by
  simpa only [perm_transpose] using h.transpose.perm hN hy

end Rule.Computed
end PermutablePRP
