import Mathlib

/-! # An infinite model of the symmetries

The heart of Section 10 says that two points which cause no loss separately cause none together. The paper has to argue
without negation, through records and certificates. Here the argument is made once, with ordinary logic, in a structure
that has infinitely many clusters and points, both named by numbers. `Rotation/Completeness` turns it into a derivation.

This file shows that holding finitely many points still loses only finitely many clusters (Lemma 10.7), and that one point
cannot cause `r` losses in succession (Lemma 10.9). -/

noncomputable section
namespace SymmetricActions
open Equiv Filter
open Function (Injective)

/-- The pairs that say that the points of `F` are held still. -/
abbrev still {Ω : Type} (F : Finset Ω) : Finset (Ω × Ω) := F.diag

/-- Sends `a` to `b`, `b` to `c` and `c` to `a`. -/
def cycle (a b c : ℕ) : Perm ℕ := swap a b * swap b c

section Cycles
variable {G : Subgroup (Perm ℕ)} {σ : Perm ℕ} {a b c a' b' c' x y : ℕ}

theorem cycle_apply (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (x : ℕ) :
    cycle a b c x = if x = a then b else if x = b then c else if x = c then a else x := by
  simp only [cycle, Perm.mul_apply, swap_apply_def]
  grind

theorem cycle_mem_of_conj (h : cycle a b c ∈ G) (hσ : σ ∈ G) (eq : σ a = a' ∧ σ b = b' ∧ σ c = c') : cycle a' b' c' ∈ G := by
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have : cycle (σ a) (σ b) (σ c) = σ * cycle a b c * σ⁻¹ := by
    simp only [cycle, swap_apply_apply, mul_assoc, inv_mul_cancel_left]
  exact this ▸ mul_mem (mul_mem hσ h) (inv_mem hσ)

/-- Three cycles through the same two points give the cycle on their third points. -/
theorem cycle_mem_of_hub (distinct : [a, b, c, x, y].Nodup) (ha : cycle a x y ∈ G) (hb : cycle b x y ∈ G)
    (hc : cycle c x y ∈ G) : cycle a b c ∈ G := by
  have : cycle a y c ∈ G := cycle_mem_of_conj ha hc (by grind [cycle_apply])
  exact cycle_mem_of_conj this hb (by grind [cycle_apply])

end Cycles

/-- What counting gives (Lemma 10.6). Take two sets of `r` clusters, `u` and `u'`, each with a spare cluster `none`. Let the
clusters of `u` be movable over growing sets `S i`, and those of `u'` over `T`. Then one cluster of each set is rotated with a
new cluster while the point `v` is held still as well. -/
structure Link (r : ℕ) where
  S : Fin r → Finset ℕ
  T : Finset ℕ
  v : ℕ
  (u u' : Option (Fin r) → ℕ)
  grows : Monotone S
  within : ∀ i, S i ⊆ T
  distinct : Injective u ∧ Injective u' ∧ ∀ i j, u i ≠ u' j

/-- `Arrow σ π` is to be read as "some symmetry permutes the clusters by `σ`, and maps the points as `π` says". -/
structure Model (r : ℕ) where
  Arrow : Perm ℕ → Finset (ℕ × ℕ) → Prop
  finitary {σ π} : Arrow σ π → ∀ᶠ β in atTop, σ β = β
  identity {τ} : (∀ p q, (p, q) ∈ τ → p = q) → Arrow 1 τ
  quotient {σ σ' π π' τ} : Arrow σ π → Arrow σ' π' → (∀ p q, (p, q) ∈ τ → ∃ o, (o, p) ∈ π ∧ (o, q) ∈ π') →
    Arrow (σ' * σ⁻¹) τ
  extend {σ π} : Arrow σ π → ∀ v, ∃ p, Arrow σ (insert (v, p) π)
  rotate : ∀ β ≥ 2, Arrow (cycle 0 1 β) (still ∅)
  link (l : Link r) (N : ℕ) :
    (∀ β ≥ N, ∀ i, Arrow (cycle (l.u (some i)) β (l.u none)) (still (l.S i)) ∧
      Arrow (cycle (l.u' (some i)) β (l.u' none)) (still l.T)) →
    ∃ β ≥ N, ∃ i j, Arrow (cycle β (l.u (some i)) (l.u' (some j))) (still (insert l.v (l.S i)))

namespace Model
variable {r : ℕ} (M : Model r) {F T : Finset ℕ} {a b c x y : ℕ} {σ σ' : Perm ℕ} {π π' τ : Finset (ℕ × ℕ)}

theorem inv (h : M.Arrow σ π) (sub : ∀ p q, (p, q) ∈ τ → (q, p) ∈ π) : M.Arrow σ⁻¹ τ :=
  one_mul σ⁻¹ ▸ M.quotient h (M.identity (τ := still (π.image Prod.fst)) (by simp)) fun p q hpq =>
    ⟨q, sub p q hpq, Finset.mem_diag.2 ⟨Finset.mem_image.2 ⟨_, sub p q hpq, rfl⟩, rfl⟩⟩

theorem mul (h : M.Arrow σ π) (h' : M.Arrow σ' π') (sub : ∀ p q, (p, q) ∈ τ → ∃ o, (p, o) ∈ π ∧ (o, q) ∈ π') :
    M.Arrow (σ' * σ) τ :=
  inv_inv σ ▸ M.quotient (M.inv (τ := π.image Prod.swap) h (by simp)) h' (by simpa using sub)

/-- The permutations of the clusters that remain when the points of `F` are held still. -/
def moves (F : Finset ℕ) : Subgroup (Perm ℕ) where
  carrier := {σ | M.Arrow σ (still F)}
  one_mem' := M.identity (by simp)
  mul_mem' h h' := M.mul h' h (by simp +contextual)
  inv_mem' h := M.inv h (by simp)

theorem moves_anti (h : F ⊆ T) : M.moves T ≤ M.moves F := fun σ hσ =>
  mul_one σ ▸ M.mul (M.moves F).one_mem hσ (by simp only [Finset.mem_diag]; grind)

/-- The cluster `u` can be moved to infinitely many places while `F` is held still. Otherwise it is *lost*. -/
def Keeps (F : Finset ℕ) (u : ℕ) : Prop := ∀ N, ∃ σ ∈ M.moves F, N ≤ σ u

/-- All but finitely many clusters survive `F`. -/
def MostSurvive (F : Finset ℕ) : Prop := ∃ x y, x ≠ y ∧ ∀ᶠ β in atTop, cycle β x y ∈ M.moves F

variable {M}

theorem Keeps.anti (h : M.Keeps T a) (sub : F ⊆ T) : M.Keeps F a := fun N =>
  (h N).imp fun _ h => ⟨M.moves_anti sub h.1, h.2⟩

theorem MostSurvive.anti (h : M.MostSurvive T) (sub : F ⊆ T) : M.MostSurvive F :=
  let ⟨x, y, ne, h⟩ := h
  ⟨x, y, ne, h.mono fun _ h => M.moves_anti sub h⟩

theorem MostSurvive.large (h : M.MostSurvive F) :
    ∃ N, ∀ a b c, N ≤ a ∧ N ≤ b ∧ N ≤ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c → cycle a b c ∈ M.moves F := by
  obtain ⟨x, y, ne, h⟩ := h
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  exact ⟨N + x + y + 1, fun a b c _ => cycle_mem_of_hub (by simp; omega) (h a (by omega)) (h b (by omega)) (h c (by omega))⟩

theorem MostSurvive.keeps (h : M.MostSurvive F) : ∀ᶠ u in atTop, M.Keeps F u :=
  let ⟨N, h⟩ := h.large
  eventually_atTop.2 ⟨N, fun u _ K => ⟨_, h u (u + K + 1) (u + K + 2) (by omega), by grind [cycle_apply]⟩⟩

/-- Any three clusters that are not lost can be rotated. -/
theorem MostSurvive.cycle_mem (h : M.MostSurvive F) (ha : M.Keeps F a) (hb : M.Keeps F b) (hc : M.Keeps F c)
    (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) : cycle a b c ∈ M.moves F := by
  obtain ⟨N, large⟩ := h.large
  have far {u} (hu : M.Keeps F u) : ∀ᶠ x in atTop, u < x ∧ cycle u x (x + 1) ∈ M.moves F := by
    obtain ⟨σ, hσ, out⟩ := hu N
    obtain ⟨K, fix⟩ := eventually_atTop.1 (M.finitary (inv_mem hσ))
    exact eventually_atTop.2 ⟨K + u + σ u + 1, fun x _ => ⟨by omega, cycle_mem_of_conj (large (σ u) x (x + 1) (by omega))
      (inv_mem hσ) ⟨σ.symm_apply_apply u, fix _ (by omega), fix _ (by omega)⟩⟩⟩
  obtain ⟨x, ⟨_, ha⟩, ⟨_, hb⟩, _, hc⟩ := ((far ha).and ((far hb).and (far hc))).exists
  exact cycle_mem_of_hub (by simp; omega) ha hb hc

variable {S : Fin r → Finset ℕ} {u u' : Fin r → ℕ}

theorem MostSurvive.link (h : M.MostSurvive T) (v : ℕ) (grows : Monotone S) (within : ∀ i, S i ⊆ T) (hu : Injective u)
    (hu' : Injective u') (apart : ∀ i j, u i ≠ u' j) (keeps : ∀ i, M.Keeps (S i) (u i)) (keeps' : ∀ j, M.Keeps T (u' j)) :
    ∃ i j, ∀ N, ∃ β ≥ N, cycle β (u i) (u' j) ∈ M.moves (insert v (S i)) := by
  by_contra! none
  have : ∀ᶠ β in atTop, M.Keeps T β ∧ ∀ i j, u i < β ∧ u' j < β ∧ cycle β (u i) (u' j) ∉ M.moves (insert v (S i)) :=
    h.keeps.and <| eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_gt_atTop _).and ((eventually_gt_atTop _).and (eventually_atTop.2 (none i j)))
  obtain ⟨N, big⟩ := eventually_atTop.1 this
  have lt (i) : u i < N ∧ u' i < N := ((big N le_rfl).2 i i).imp_right And.left
  have distinct : Injective (Option.elim · N u) ∧ Injective (Option.elim · (N + 1) u') ∧
      ∀ i j, Option.elim i N u ≠ Option.elim j (N + 1) u' := by
    clear none this big
    refine ⟨?_, ?_, ?_⟩ <;> rintro (_ | i) (_ | j) <;> simp [hu.eq_iff, hu'.eq_iff, apart] <;> grind
  obtain ⟨β, le, i, j, mem⟩ := M.link ⟨S, T, v, _, _, grows, within, distinct⟩ (N + 2) fun β _ i => by
    have := lt i
    dsimp only [Option.elim]
    have hβ := (big β (by omega)).1
    exact ⟨(h.anti (within i)).cycle_mem (keeps i) (hβ.anti (within i)) ((big N le_rfl).1.anti (within i)) (by omega),
      h.cycle_mem (keeps' i) hβ (big (N + 1) N.le_succ).1 (by omega)⟩
  exact ((big β (by omega)).2 i j).2.2 mem

/-- **One point cannot cause `r` losses in succession** (Lemma 10.9). -/
theorem MostSurvive.keeps_some (h : M.MostSurvive T) (v : ℕ) (grows : Monotone S) (within : ∀ i, S i ⊆ T) (hu : Injective u)
    (keeps : ∀ i, M.Keeps (S i) (u i)) : ∃ i, M.Keeps (insert v (S i)) (u i) := by
  obtain ⟨N, big⟩ := eventually_atTop.1 (h.keeps.and (eventually_all.2 fun i => eventually_gt_atTop (u i)))
  obtain ⟨i, j, often⟩ := h.link (u' := fun j => N + j) v grows within hu (fun _ _ eq => Fin.ext (Nat.add_left_cancel eq))
    (fun i _ => ((big _ (N.le_add_right _)).2 i).ne) keeps fun _ => (big _ (N.le_add_right _)).1
  refine ⟨i, fun K => ?_⟩
  obtain ⟨β, le, mem⟩ := often (K + N + j + 1)
  have := (big N le_rfl).2 i
  refine ⟨_, inv_mem mem, ?_⟩
  rw [Perm.inv_eq_iff_eq.2 ((cycle_apply (by omega) (by omega) (by omega) β).trans (ite_eq_left rfl)).symm]
  omega

/-- **One more point loses only finitely many clusters** (Lemma 10.7). -/
theorem MostSurvive.insert (h : M.MostSurvive F) (v : ℕ) : M.MostSurvive (insert v F) := by
  have pick {P : ℕ → Prop} (often : ∀ N, ∃ β ≥ N, P β) (N : ℕ) :
      ∃ u : Fin r → ℕ, Injective u ∧ ∀ i, P (u i) ∧ M.Keeps F (u i) ∧ N < u i := by
    obtain ⟨u, mono, good⟩ := extraction_of_frequently_atTop
      ((frequently_atTop.2 often).and_eventually (h.keeps.and (eventually_gt_atTop N)))
    exact ⟨_, mono.injective.comp Fin.val_injective, fun _ => good _⟩
  -- Infinitely many cycles join any two complementary infinite sets of clusters.
  have join {P : ℕ → Prop} (yes : ∀ N, ∃ β ≥ N, P β) (no : ∀ N, ∃ β ≥ N, ¬P β) (N : ℕ) :
      ∃ a b, P a ∧ ¬P b ∧ N < a ∧ N < b ∧ ∀ K, ∃ β ≥ K, cycle β a b ∈ M.moves (Insert.insert v F) := by
    obtain ⟨u, hu, good⟩ := pick yes N
    obtain ⟨u', hu', good'⟩ := pick no N
    obtain ⟨i, j, often⟩ := h.link (S := fun _ => F) v monotone_const (fun _ => subset_rfl) hu hu'
      (fun i j eq => (good' j).1 (eq ▸ (good i).1)) (fun i => (good i).2.1) fun j => (good' j).2.1
    exact ⟨_, _, (good i).1, (good' j).1, (good i).2.2, (good' j).2.2, often⟩
  obtain ⟨x, y, even, odd, -, -, often⟩ := join (P := (· % 2 = 0)) (fun N => ⟨2 * N, by omega⟩) (fun N => ⟨2 * N + 1, by omega⟩) 0
  refine ⟨x, y, by omega, eventually_atTop.2 ?_⟩
  by_contra! missed
  obtain ⟨a, b, ha, hb, _, _, often⟩ := join often missed (x + y)
  obtain ⟨β, _, mem⟩ := often (a + b + 1)
  have ne : a ≠ b := fun eq => hb (eq ▸ ha)
  refine hb (cycle_mem_of_conj ha mem ?_)
  simp only [cycle_apply (show β ≠ a by omega) (show β ≠ b by omega) ne]
  grind only

/-- Most clusters survive any finite set of points. -/
theorem mostSurvive (M : Model r) (F : Finset ℕ) : M.MostSurvive F := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, by decide, eventually_atTop.2 ⟨2, fun β hβ =>
      have mem : cycle 0 1 β ∈ M.moves ∅ := M.rotate β hβ
      cycle_mem_of_conj mem (mul_mem mem mem) (by simp only [Perm.mul_apply]; grind [cycle_apply])⟩⟩
  | insert v F _ ih => exact ih.insert v

end Model
end SymmetricActions
