import NoAdvice.PublicKeys.Generators
import ThreeXors.Background.Library
import ThreeXors.PublicKeys.PathHiding.PolynomialTimeTreePrograms

/-! # Chains and trees of keys

For circuits, long generators and trees of keys are proved secure by induction on the depth. An algorithm cannot compose
a growing number of reductions, so each induction becomes one hybrid argument. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Generator
open Pke Pke.Path Unif Function

/-- The key at time j, if k is the key at time i and step number t applies `G t`. -/
def keyAt {K Y : Type} (G : ℕ → K → K × Y) (i : ℕ) (k : K) : ℕ → K
  | 0 => k
  | j + 1 => if j < i then k else (G j (keyAt G i k j)).1

theorem keyAt_of_le {K Y : Type} (G : ℕ → K → K × Y) {i j : ℕ} (le : j ≤ i) (k : K) : keyAt G i k j = k := by
  cases j
  exacts [rfl, ite_eq_left le]

theorem keyAt_of_lt {K Y : Type} (G : ℕ → K → K × Y) {i j : ℕ} (lt : i < j) (k : K) :
    keyAt G i k j = keyAt G (i + 1) (G i k).1 j := by
  induction lt with
  | refl => rw [keyAt_of_le G le_rfl, keyAt, ite_eq_right (lt_irrefl _), keyAt_of_le G le_rfl]
  | @step j lt ih => rw [keyAt, keyAt, ite_eq_right (Nat.lt_asymm lt), ite_eq_right (Nat.not_lt.2 lt), ih]

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {K Y : α → Type} {d : α → ℕ}
  [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Nonempty (K a)]
  [∀ a, Coded (Y a)] [∀ a, Finite (Y a)] [∀ a, Nonempty (Y a)]

/-- **A chain of keys.** Every step turns a key into a new key and an output. Then all the outputs and the last key look
uniform. In hybrid i, the first i outputs and the key at time i are uniform. -/
theorem chain (G : ∀ a, ℕ → K a → K a × Y a) (h : LooksUniform (ext e fun _ => ℕ) fun p => G p.1 p.2) (hd : PTime e d)
    (hK : Coins e K) (hY : Coins e Y) (hG : PTime (ext (ext e fun _ => ℕ) fun p => K p.1) fun q => G q.1.1 q.1.2 q.2) :
    LooksUniform e fun a k => (fun j : Fin (d a) => (G a j (keyAt (G a) 0 k j)).2, keyAt (G a) 0 k (d a)) := by
  have time : PTime (ext e fun a => ℕ × K a × ℕ) fun p => keyAt (G p.1) p.2.1 p.2.2.1 p.2.2.2 :=
    PTime.recurrence (σ := fun (p : Σ a, ℕ × K a × ℕ) => keyAt (G p.1) p.2.1 p.2.2.1)
      (f := fun p j k => if j < p.2.1 then p.2.2.1 else (G p.1 j k).1) hK.weaken.bounded (fun _ _ _ => rfl)
      (by ptime) PTime.var.snd.fst (by ptime)
  let H (a) (i : ℕ) (p : (Fin (d a) → Y a) × K a) : (Fin (d a) → Y a) × K a :=
    (fun j => if j.val < i then p.1 j else (G a j (keyAt (G a) i p.2 j)).2, keyAt (G a) i p.2 (d a))
  refine (Secure.chain (fun a i => law (H a i)) hd ?_).congr (fun a => (law_snd (Ξ := Fin (d a) → Y a) _).symm)
    fun a => (law_congr fun p => Prod.ext (funext fun j => (ite_eq_left j.2).symm) (keyAt_of_le _ le_rfl _).symm :
      law (fun p => p) = law (H a (d a)))
  refine (Secure.step (Y := fun _ y => y)
    (h.pull (e' := ext e fun a => Fin (d a)) fun p => ⟨p.1, p.2.val⟩)
    (fun p (u : Fin (d p.1) → Y p.1) y => H p.1 (p.2 + 1) (update u p.2 y.2, y.1)) (by ptime)
    (by unfold H; ptime)).congr (fun ⟨a, i⟩ => law_congr fun ⟨u, k⟩ => ?_) fun ⟨a, i⟩ => ?_
  · refine Prod.ext (funext fun j => ?_) (keyAt_of_lt _ i.2 _)
    rcases lt_trichotomy j.val i.val with lt | eq | gt
    · simp [H, lt, Nat.lt_succ_of_lt lt, Fin.ne_of_val_ne lt.ne]
    · simp [H, Fin.ext eq, keyAt_of_le]
    · simp only [H, ite_eq_right (Nat.lt_asymm gt), ite_eq_right (Nat.not_lt.2 (Nat.succ_le_of_lt gt)), keyAt_of_lt _ gt]
  · have fresh : (law fun p : (Fin (d a) → Y a) × K a × Y a => (update p.1 i p.2.2, p.2.1)) = unif _ :=
      IsPart.law_set (get := fun p : (Fin (d a) → Y a) × K a => p.1 i) (isPart_update i).fst ▸
        law_equiv (Equiv.prodAssoc ..).symm fun p : ((Fin (d a) → Y a) × K a) × Y a => (update p.1.1 i p.2, p.1.2)
    exact (law_comp fresh (H a (i + 1))).symm

omit [∀ a, Coded (Y a)] [∀ a, Finite (Y a)] [∀ a, Nonempty (Y a)] in
/-- One bit of stretch gives any polynomial number of bits (Lemma 7.5(g)). -/
theorem stream {G : ∀ a, K a → K a × F2} (h : LooksUniform e G) (hd : PTime e d) (hK : Coins e K)
    (hG : PTime (ext e K) fun p => G p.1 p.2) : LooksUniform e fun a => Pke.stream (G a) (d a) := by
  have same (a k j) : keyAt (fun _ => G a) 0 k j = (fun k => (G a k).1)^[j] k := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ← ih]; rfl
  have := image (chain (Y := fun _ => F2) (fun a _ => G a) h.weaken hd hK (.const F2) (by ptime)) (fun _ p => p.1)
    fun _ => law_fst fun y => y
  simp only [same] at this
  exact this

variable {P : ∀ a, Program (K a) (Y a)} (next : LooksUniform e fun a => (P a).next)
  (out : LooksUniform e fun a => (P a).out) (hP : Program.Computed e P)
  (hd : PTime e d) (hK : Coins e K) (hY : Coins e Y)
include next out hP hd hK hY

/-- **A punctured key** (Proposition 20.3). The keys beside a path and the output at its end look uniform. -/
theorem leaving {z : ∀ a, V (d a)} (hz : PTime e z) :
    LooksUniform e fun a k => ((P a).leaving k (z a), (P a).value k (z a)) := by
  obtain ⟨hnext, hout⟩ := hP
  -- Step j of the chain goes to the child on the path, and outputs the key of its sibling.
  let G (a) (j : ℕ) (k : K a) :=
    ((P a).next k ((List.ofFn (z a)).getD j 0), (P a).next k ((List.ofFn (z a)).getD j 0 + 1))
  have children (a) (b : F2) : (law fun y : F2 → K a => (y b, y (b + 1))) = unif (K a × K a) :=
    law_bijective (bijective_iff_has_inverse.2 ⟨fun p c => if c = b then p.1 else p.2,
      fun y => funext fun c => by
        dsimp only
        split_ifs with eq
        exacts [congrArg y eq.symm, congrArg y (F2.add_one_eq_of_ne eq)], fun p => by simp⟩)
  have step := image (next.weaken (Ξ := fun _ => ℕ))
    (fun p y => (y ((List.ofFn (z p.1)).getD p.2 0), y ((List.ofFn (z p.1)).getD p.2 0 + 1)))
    fun p => children p.1 _
  have along := chain G step hd hK hK (by unfold G; ptime)
  have node (a k j) (le : j ≤ d a) : keyAt (G a) 0 k j = (P a).node k ((List.ofFn (z a)).take j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.take_succ_eq_append_getElem (by simpa using le), Program.node_append, ← ih (by omega)]
      simp [keyAt, G, Program.node, treeLeaf, show j < d a from le]
  refine (derive along (fun a p => (p.1, (P a).out p.2))
    (beside (G := fun a (L : Fin (d a) → K a) => L) (.refl _) out)).congr
    (fun a => law_congr fun k => Prod.ext (funext fun j => ?_) ?_) fun _ => rfl
  · simp only [node a k j j.2.le, Program.leaving, leave, Program.node_append]
    simp [G, Program.node, treeLeaf]
  · simp only [node a k _ le_rfl, List.take_of_length_le (l := List.ofFn (z a)) List.length_ofFn.le]
    rfl

/-- **A tree of keys** (Lemma 7.5(g)). The outputs at all the leaves look uniform. In hybrid i, the keys at depth i are
uniform. -/
theorem leaves (few : PBound e fun a => 2 ^ d a) : LooksUniform e fun a k (z : V (d a)) => (P a).value k z := by
  have all := Listed.cube hd few
  have hnode := hP.node hK.bounded
  obtain ⟨hnext, hout⟩ := hP
  let H (a) (i : ℕ) (T : V (d a) → K a) (z : V (d a)) : K a :=
    (P a).node (T fun j => if j.val < i then z j else 0) ((List.ofFn z).drop i)
  have keys : LooksUniform e fun a k (z : V (d a)) => (P a).node k (List.ofFn z) := by
    refine (Secure.chain (fun a i => law (H a i)) hd ?_).congr
      (fun a => (law_comp (law_apply (K := fun _ : V (d a) => K a) fun _ => 0) _).symm)
      fun a => (law_congr fun T => funext fun z => ?_ : law (fun T => T) = law (H a (d a)))
    swap
    · simp [H, List.drop_of_length_le, Program.node, treeLeaf]
    have level := LooksUniform.pi (ι := fun a => V (d a)) (fun a _ => (P a).next) next.weaken
      (hG := .lam (.const F2) (by ptime))
    refine (level.weaken.map (fun (p : Σ a, Fin (d a)) T => H p.1 (p.2 + 1) fun z => T (update z p.2 0) (z p.2))
      (by unfold H; ptime)).congr (fun ⟨a, i⟩ => law_congr fun T => funext fun z => ?_) fun ⟨a, i⟩ => ?_
    · have parent : update (fun j : Fin (d a) => if j.val < i + 1 then z j else 0) i 0 =
          fun j : Fin (d a) => if j.val < i then z j else 0 := funext fun j => by
        by_cases same : j = i
        · simp [same]
        · rw [update_of_ne same]
          exact if_congr (by have := Fin.val_ne_of_ne same; omega) rfl rfl
      simp only [H, parent, ite_eq_left (Nat.lt_succ_self _)]
      rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn]
      rfl
    · have inj : Injective fun z : V (d a) => (update z i 0, z i) :=
        LeftInverse.injective (g := fun p => update p.1 i p.2) fun z => by simp
      exact (law_comp ((law_comp (law_bijective (Equiv.curry (V (d a)) F2 (K a)).symm.bijective) _).trans
        (law_restrict inj)) (H a (i + 1))).symm
  exact derive keys (fun a T z => (P a).out (T z)) (LooksUniform.pi (fun a _ => (P a).out) out.weaken)

end NoAdvice.Generator
