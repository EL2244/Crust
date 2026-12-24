import Vrf.Hash.Secrecy.Proof.Base
/-! # The family of chain trees meets the conditions of delayed programming -/
noncomputable section
namespace Vrf.Hash.Secrecy
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay
variable {X Msg T : Type} (e : Point Node Node Msg ↪ X) {s : ChainTree.Shape} (n : ℕ) (D : Seeds s T)

/-- The seed and index of a derived seed or of the top of a chain. -/
def Seeds.src : T ⊕ Fin (2 ^ s.h) → Option (T × Fin (2 ^ 32)) := Sum.elim D.up fun c => some (D.top c)
def derived : T ⊕ Fin (2 ^ s.h) → Name s T := Sum.elim .seed (.link · (Fin.last _))
structure Seeds.Sound : Prop where
  below : ∀ t p, D.up t = some p → D.rank p.1 < D.rank t
  apart : ∀ a b p, D.src a = some p → D.src b = some p → a = b
theorem tree_inj {k k' : ℕ} (a : k < 2 * 2 ^ s.h) (b : k' < 2 * 2 ^ s.h) (h : (tree s k : Name s T) = tree s k') : k = k' := by
  unfold tree at h
  split_ifs at h with c d
  · exact congrArg Fin.val (Name.inner.inj h)
  · have := congrArg Fin.val (Name.link.inj h).1
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
theorem tree_leaf (c : Fin (2 ^ s.h)) : (tree s (2 ^ s.h + c) : Name s T) = .link c 0 := by
  rw [tree, dif_neg (by omega)]; congr 1; exact Fin.ext (by simp)
variable [Fintype T]
theorem tree_pub (u k) : (u, tree s k) ∈ (D.family e n).pub := by
  unfold tree; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
/-- The four kinds of points. -/
inductive View : Fin n × Name s T ⊕ Entry s n Msg → (Values s n T → Point Node Node Msg) → Set (Fin n × Name s T) → Prop
  | seed (u a p) : D.src a = some p → View (.inl (u, derived a)) (fun v => .secret (v (u, .seed p.1)) p.2) {(u, .seed p.1)}
  | inner (u) (k : Fin (2 ^ s.h)) : k.1 ≠ 0 → View (.inl (u, .inner k))
      (fun v => .parent (v (u, tree s (2 * k))) (v (u, tree s (2 * k + 1)))) {(u, tree s (2 * k)), (u, tree s (2 * k + 1))}
  | step (u c) (j : Fin s.L) : View (.inl (u, .link c j.castSucc)) (fun v => .step (v (u, .link c j.succ))) {(u, .link c j.succ)}
  | tip (u p m) : View (.inr (u, p, m)) (fun v => .output (v (u, tree s 1)) (ix p.1) (ix (p.2 + 1)) (v (u, .link p.1 p.2.succ)) m)
      {(u, tree s 1), (u, .link p.1 p.2.succ)}
variable {e n D}
theorem spec_of {u a} {f : (Name s T → Node) → Point Node Node Msg} {J} (h : ∀ v, D.source v a = some (f v, J)) :
    (D.family e n).Live (.inl (u, a)) ∧ (∀ v, (D.family e n).point (.inl (u, a)) v = e (f fun b => v (u, b))) ∧
      ∀ i, i ∈ (D.family e n).ins (.inl (u, a)) ↔ i.1 = u ∧ i.2 ∈ J := by
  simp only [Seeds.family, Family.Live, h, Set.mem_ofPred_eq, Option.mem_def, Option.some.injEq, exists_eq_left']
  exact ⟨rfl, fun _ => rfl, fun _ => trivial⟩
theorem View.spec {a f I} (h : View n D a f I) :
    (D.family e n).Live a ∧ (∀ v, (D.family e n).point a v = e (f v)) ∧ (D.family e n).ins a = I := by
  cases h with
  | seed u a p h =>
    have := spec_of (e := e) (D := D) (u := u) (a := derived a) (f := fun v => .secret (v (.seed p.1)) p.2) (J := {.seed p.1}) fun v => by
      rcases a with t | c
      · exact congrArg (Option.map _) h
      · obtain rfl : D.top c = p := Option.some.inj h
        exact dif_neg (lt_irrefl _)
    exact ⟨this.1, this.2.1, Set.ext fun i => (this.2.2 i).trans (by simp [Prod.ext_iff])⟩
  | inner u k h =>
    have := spec_of (e := e) (D := D) (u := u) (a := .inner k) fun v => if_neg h
    exact ⟨this.1, this.2.1, Set.ext fun i => (this.2.2 i).trans (by simp [Prod.ext_iff, and_or_left])⟩
  | step u c j =>
    have := spec_of (e := e) (D := D) (u := u) (a := .link c j.castSucc) fun v => dif_pos j.2
    exact ⟨this.1, this.2.1, Set.ext fun i => (this.2.2 i).trans (Prod.ext_iff (x := i) (y := (u, .link c j.succ))).symm⟩
  | tip u p m => exact ⟨trivial, fun _ => rfl, rfl⟩
theorem view {a} (l : (D.family e n).Live a) : ∃ f I, View n D a f I := by
  rcases a with ⟨u, t | k | ⟨c, j⟩⟩ | ⟨u, p, m⟩
  · cases h : D.up t with
    | none => simp [Seeds.family, Seeds.source, Family.Live, h] at l
    | some p => exact ⟨_, _, .seed u (.inl t) p h⟩
  · exact ⟨_, _, .inner u k fun h => by simp only [Seeds.family, Seeds.source, Family.Live, if_pos h] at l; cases l⟩
  · induction j using Fin.lastCases
    exacts [⟨_, _, .seed u (.inr c) _ rfl⟩, ⟨_, _, .step u c _⟩]
  · exact ⟨_, _, .tip u p m⟩
theorem rank_tree (u : Fin n) {k : Fin (2 ^ s.h)} {k' : ℕ} (h : k < k') :
    (D.family e n).rank (u, tree s k') < (D.family e n).rank (u, .inner k) := by
  have := k.2
  unfold tree; split_ifs <;> simp only [Seeds.family] <;> omega
theorem card_names : Fintype.card (Fin n × Name s T) ≤ n * (Fintype.card T + 2 ^ s.h * (s.L + 2)) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ ((Fintype.card_le_of_surjective
    (fun x : T ⊕ Fin (2 ^ s.h) ⊕ Fin (2 ^ s.h) × Fin (s.L + 1) => x.elim .seed (Sum.elim .inner fun y => Name.link y.1 y.2))
    fun | .seed t => ⟨.inl t, rfl⟩ | .inner k => ⟨.inr (.inl k), rfl⟩ | .link c j => ⟨.inr (.inr (c, j)), rfl⟩).trans ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact le_of_eq (by ring)
instance {A B C : Type} : Nonempty (Point A B C) := ⟨.salt 0⟩
theorem family_hidden {δ : ℝ} (h₁ : (n * Fintype.card T : ℕ) / 2 ^ 256 ≤ δ) (h₂ : (n * (2 ^ s.h * s.L) : ℕ) / 2 ^ 256 ≤ δ) :
    (D.family e n).Hidden (fun _ => True) δ := by
  refine ⟨le_trans (by positivity) h₁, fun S w x => ?_⟩
  have tp (u k) : (D.family e n).Known S (u, tree s k) := .pub (tree_pub e n D u k)
  by_cases c : ∃ y i, e (.secret y i) = x
  · obtain ⟨y, i, rfl⟩ := c
    refine le_trans (pr_mono _ fun u ⟨_, _, a, l, no, h⟩ => ?_) ((pr_guess_of spread_node ((D.family e n).Known S) w
      (fun a : Fin n × T => (a.1, .seed a.2)) y).trans (by simpa [div_eq_mul_inv] using h₁))
    obtain ⟨f, I, v⟩ := view l
    rw [Family.Open, (v.spec (e := e)).2.2] at no
    have := e.injective ((v.spec.2.1 _).symm.trans h)
    cases v with
    | seed u a p => exact ⟨(u, p.1), by simpa using no, (Point.secret.inj this).1⟩
    | _ => cases this
  let y : Point Node Node Msg → Node := fun | .step y | .output _ _ _ y _ => y | _ => 0
  refine le_trans (pr_mono _ fun u ⟨_, _, a, l, no, h⟩ => ?_) ((pr_guess_of spread_node ((D.family e n).Known S) w
    (fun a : Fin n × s.Pos => (a.1, .link a.2.1 a.2.2.succ)) (y (invFun e x))).trans (by simpa [div_eq_mul_inv] using h₂))
  obtain ⟨f, I, v⟩ := view l
  rw [Family.Open, (v.spec (e := e)).2.2] at no
  rw [v.spec.2.1] at h
  rw [← h, leftInverse_invFun e.injective]
  cases v with
  | seed u a p => exact (c ⟨_, _, h⟩).elim
  | inner u k => simp [tp] at no
  | step u c j => exact ⟨(u, c, j), by simpa using no, rfl⟩
  | tip u p m => exact ⟨(u, p), by simpa [tp] using no, rfl⟩
theorem family_ok (ok : D.Sound) {δ : ℝ} {M : ℕ} (hM : Fintype.card T + 2 ^ s.h * (s.L + 2) ≤ M)
    (h₁ : (n * Fintype.card T : ℕ) / 2 ^ 256 ≤ δ) (h₂ : (n * (2 ^ s.h * s.L) : ℕ) / 2 ^ 256 ≤ δ) :
    (D.family e n).Ok ((n * M : ℕ) ^ 2 / 2 ^ 257) δ where
  nonneg := le_trans (by positivity) h₁
  reads a v v' h := by
    by_cases l : (D.family e n).Live a
    · obtain ⟨f, I, w⟩ := view l
      rw [(w.spec (e := e)).2.2] at h
      rw [w.spec.2.1, w.spec.2.1]
      cases w <;> simp_all
    · rcases a with ⟨u, t | k | ⟨c, j⟩⟩ | _
      · cases h : D.up t <;> simp_all [Seeds.family, Seeds.source, Family.Live]
      · simp_all [Seeds.family, Seeds.source, Family.Live]
      · simp only [Seeds.family, Seeds.source, Family.Live] at l; split at l <;> simp at l
      · exact (l trivial).elim
  below i l j hj := by
    obtain ⟨f, I, w⟩ := view (a := .inl i) l
    rw [(w.spec (e := e)).2.2] at hj
    cases w with
    | seed u a p h =>
      obtain rfl := hj
      rcases a with t | c
      · exact ok.below t p h
      · have := Finset.le_sup (f := D.rank) (Finset.mem_univ p.1)
        simp only [Seeds.family, derived, Sum.elim]; omega
    | inner u k h => rcases hj with rfl | rfl <;> exact rank_tree u (by omega)
    | step u c j => obtain rfl := hj; have := j.2; simp only [Seeds.family, Fin.val_succ, Fin.val_castSucc]; omega
  apart v a b g la lb h := by
    obtain ⟨f, I, w⟩ := view la
    obtain ⟨f', I', w'⟩ := view lb
    rw [w.spec.2.1, w'.spec.2.1] at h
    replace h := e.injective h
    replace g : ∀ i j, v i = v j ↔ i = j := fun _ _ => Injective.eq_iff g
    have := s.hh; have hL := s.hL
    cases w <;> cases w' <;> simp only [reduceCtorEq, Point.secret.injEq, Point.parent.injEq, Point.step.injEq, Point.output.injEq, g,
      Prod.mk.injEq, Name.seed.injEq, Name.link.injEq, Fin.succ_inj] at h
    · rename_i p hp _ _ p' hp'
      obtain rfl : p = p' := Prod.ext h.1.2 h.2
      rw [h.1.1, ok.apart _ _ p hp hp']
    · rename_i k _ _ k' _
      have := tree_inj (by have := k.2; omega) (by have := k'.2; omega) h.1.2
      rw [h.1.1, show k = k' from Fin.ext (by omega)]
    · rw [h.1, h.2.1, h.2.2]
    · rename_i p _ _ p' _
      rw [h.1.1, h.2.2.2.2, show p = p' from Prod.ext h.2.2.2.1.2.1 h.2.2.2.1.2.2]
  rare := by
    refine (pr_birthday spread_node id injective_id).trans ?_
    have : (Fintype.card (Fin n × Name s T) : ℝ) ≤ (n * M : ℕ) := Nat.cast_le.2 (card_names.trans (Nat.mul_le_mul_left _ hM))
    rw [show ((n * M : ℕ) : ℝ) ^ 2 / 2 ^ 257 = (n * M : ℕ) ^ 2 / 2 * (1 / 2 ^ 256) by rw [pow_succ 2 256]; ring]
    gcongr
  hidden S w x := le_trans (pr_mono _ fun _ a => ⟨a.1, trivial, a.2⟩) ((family_hidden h₁ h₂).2 S w x)

/-! ## The values under a fixed hash -/
section
variable {g : X → Node} {z v : Values s n T} (sol : (D.family e n).Solves g z v)
include sol
theorem View.value {i f I} (h : View (Msg := Msg) n D (.inl i) f I) : v i = g (e (f v)) := by
  rw [sol i, if_pos (show (D.family e n).hashed i from (h.spec (e := e)).1), h.spec.2.1]
theorem link_eq (u c) (j : Fin (s.L + 1)) : v (u, .link c j) =
    ChainTree.down (M := Id) (g ∘ e) (s.L - j) (g (e (.secret (v (u, .seed (D.top c).1)) (D.top c).2))) := by
  rw [ChainTree.down_eq]
  induction j using Fin.reverseInduction with
  | last => simpa [derived] using (View.seed u (.inr c) _ rfl).value sol
  | cast j ih =>
    rw [(View.step u c j).value sol, ih, show s.L - j.castSucc = s.L - j.succ + 1 by have := j.2; simp; omega,
      Function.iterate_succ_apply']; rfl
theorem inner_eq (u) (k) (a : k ≠ 0) (b : k < 2 ^ s.h) :
    v (u, tree s k) = g (e (.parent (v (u, tree s (2 * k))) (v (u, tree s (2 * k + 1))))) := by
  rw [tree, dif_pos b]; exact (View.inner u ⟨k, b⟩ a).value sol
variable {u : Fin n} {head : ℕ → Node} (hh : ∀ c : Fin (2 ^ s.h), head c = v (u, .link c 0))
include hh
theorem root_eq : nodeI (ChainTree.par (M := Id) (g ∘ e)) head s.h 0 = v (u, tree s 1) := by
  refine (node_heap (val := fun k => v (u, tree s k)) (inner_eq sol u) (fun c hc => (hh ⟨c, hc⟩).trans (by rw [← tree_leaf]))
    s.h 0 le_rfl (by simp)).trans (by simp)
theorem path_eq (c : Fin (2 ^ s.h)) : siblingsI (ChainTree.par (M := Id) (g ∘ e)) head s.h c = path v u c :=
  siblings_heap (val := fun k => v (u, tree s k)) (inner_eq sol u) (fun c hc => (hh ⟨c, hc⟩).trans (by rw [← tree_leaf])) c.2
end
end Vrf.Hash.Secrecy
