import Vrf.Vole.Aes.Proof.LemmaB
import Vrf.Vole.Aes.Statement.Count
import Vrf.Vole.Proof.Val
/-! # From the AES trees to the trees in terms of arguments -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function Cipher

theorem f2 (a : F2) : a = 0 ∨ a = 1 := by revert a; decide
theorem blk_self (x : Blk) : x + x = 0 := funext fun k => CharTwo.add_self_eq_zero (x k)
theorem orth_add (x y : Blk) : orth (x + y) = orth x + orth y := by
  funext k; simp only [orth, Pi.add_apply]; split <;> ring
theorem orth_zero {x : Blk} (h : orth x = 0) : x = 0 := by
  have lo : ∀ k : Fin 128, k.val < 64 → x k = 0 := fun k hk => by
    simpa [orth, show ¬ (k.val + 64 < 64) by omega] using congrFun h ⟨k + 64, by omega⟩
  funext k
  by_cases hk : k.val < 64
  · exact lo k hk
  · have := congrFun h ⟨k - 64, by omega⟩
    simp only [orth, show k.val - 64 < 64 by omega, dif_pos, lo ⟨k - 64, by omega⟩ (by simp; omega), zero_add,
      show k.val - 64 + 64 = k by omega] at this
    exact this
theorem orth_one_zero {x : Blk} (h : orth x + x = 0) : x = 0 := by
  have hi : ∀ k : Fin 128, k.val < 64 → ∀ e, x ⟨k + 64, e⟩ = 0 := fun k hk e => by
    have := congrFun h k
    simp only [orth, Pi.add_apply, hk, dif_pos, Pi.zero_apply] at this
    linear_combination this - CharTwo.add_self_eq_zero (x k)
  funext k
  by_cases hk : k.val < 64
  · have := congrFun h ⟨k + 64, by omega⟩
    simpa [orth, show ¬ (k.val + 64 < 64) by omega, hi k hk] using this
  · simpa [show k.val - 64 + 64 = k by omega] using hi ⟨k - 64, by omega⟩ (by simp; omega) (by simp; omega)
theorem eq_of_add {x y : Blk} (h : x + y = 0) : x = y := by linear_combination h - blk_self y

/-- The index of a node, from its turns. -/
def ixL : List Bool → Blk
  | [] => 0
  | b :: π => ixL π + fun k => if k.val = π.length ∧ b then 1 else 0
theorem ixL_high {π : List Bool} {k : Fin 128} (h : π.length ≤ k) : ixL π k = 0 := by
  induction π with
  | nil => rfl
  | cons b π ih => simp at h; simp [ixL, ih (by omega), show k.val ≠ π.length by omega]
theorem ixL_inj {π π' : List Bool} (e : π.length = π'.length) (l : π.length ≤ 128) (h : ixL π = ixL π') : π = π' := by
  induction π generalizing π' with
  | nil => exact (List.length_eq_zero_iff.1 e.symm).symm
  | cons b π ih =>
    obtain _ | ⟨b', π'⟩ := π'
    · simp at e
    simp at e l
    have := congrFun h ⟨π.length, by omega⟩
    simp only [ixL, Pi.add_apply, ixL_high (π := π) (k := ⟨π.length, by omega⟩) le_rfl,
      ixL_high (π := π') (k := ⟨π.length, by omega⟩) e.ge, ← e, true_and] at this
    obtain rfl : b = b' := by cases b <;> cases b' <;> simp_all
    rw [ixL, ixL, e, add_left_inj] at h
    rw [ih e (by omega) h]
/-- The AES tree with D levels of turns. -/
def form (D : ℕ) (hD : D ≤ 128) : Form Blk where
  D := D
  φ b u := orth u + if b then u else 0
  κ | [] => 0 | b :: π => orth (ixL π) + (if b then ixL π else 0) + ixL (b :: π)
  sides u v h := by simpa using h
  apart b π π' e l h := by
    refine ixL_inj e (by omega) (eq_of_add ?_)
    simp only [ixL, e, ← add_assoc, add_left_inj] at h
    cases b
    · refine orth_one_zero ?_
      rw [orth_add]; simp at h
      linear_combination h + blk_self (ixL π') + blk_self (orth (ixL π'))
    · refine orth_zero ?_
      rw [orth_add]; simp only [if_true] at h
      linear_combination h - blk_self (ixL π) + blk_self (ixL π') + blk_self (orth (ixL π'))

/-- The turns of an index, the last first. -/
def toL : (k : ℕ) → Bits (Fin k) → List Bool
  | 0, _ => []
  | k + 1, j => decide (j (Fin.last k) = 1) :: toL k (Fin.init j)
@[simp] theorem length_toL (k j) : (toL k j).length = k := by induction k <;> simp [toL, *]
theorem toL_inj (k) : Injective (toL k) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro a b h
    simp only [toL, List.cons.injEq, decide_eq_decide] at h
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, ih h.2]
    rcases f2 (a (Fin.last k)) with x | x <;> rcases f2 (b (Fin.last k)) with y | y <;> simp_all
theorem ixL_toL (k j) : ixL (toL k j) = idx j := by
  induction k with
  | zero => funext b; simp [toL, ixL, idx]
  | succ k ih =>
    funext b
    simp only [toL, ixL, ih, idx, Pi.add_apply, length_toL, decide_eq_true_eq]
    rcases lt_trichotomy b.val k with h | h | h
    · simp [h, h.ne, show b.val < k + 1 by omega, Fin.init]
    · rcases f2 (j (Fin.last k)) with x | x <;> simp [h, x] <;> exact x.symm
    · simp [show ¬ b.val < k + 1 by omega, show ¬ b.val < k by omega, h.ne']

variable {Com : Type} {F : Form Blk} {w : Tab Blk Com} {Γ : List Bool → Com}
variable (F w Γ) in
/-- The choices of seeds for the siblings of the path to a node. -/
def ways : List Bool → ℕ
  | [] => 1
  | b :: π => ways π * F.fit w Γ (F.D - π.length - 1) ((!b) :: π)
theorem sum_ways {h π} (e : π.length + h = F.D) : ∑ ρ ∈ paths h, ways F w Γ (ρ ++ π) = ways F w Γ π * F.opens w Γ h π := by
  induction h generalizing π with
  | zero => simp [paths, Form.opens]
  | succ h ih =>
    rw [sum_paths, Form.opens, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [List.append_assoc, List.singleton_append]
    rw [ih (by simp; omega), ways, show F.D - π.length - 1 = h by omega]; ring

variable {D : ℕ} {hD : D ≤ 128} {T : Count.Nodes (Fin 128)}
theorem step_toL {m} (p : Idx m) (s : Blk) (j : Idx (m + 1)) (e : Fin.init j = p)
    (hT : T m p s = w.G (m + 1) (s + idx p) + orth s) :
    (form D hD).step w (decide (j (Fin.last _) = 1)) (toL _ p) (s + idx p) = T m p s + j (Fin.last _) • s + idx j := by
  rw [← ixL_toL _ j, show toL _ j = _ :: toL _ (Fin.init j) from rfl, e, hT]
  simp only [Form.step, form, length_toL, ixL_toL, orth_add]
  rcases f2 (j (Fin.last _)) with x | x <;> simp only [x, decide_true, zero_ne_one, decide_false, if_true, zero_smul, one_smul]
  · simp only [Bool.false_eq_true, if_false]; linear_combination blk_self (orth (idx p))
  · linear_combination blk_self (orth (idx p)) + blk_self (idx p)
theorem flip_ne {k} (j : Bits (Fin (k + 1))) : (Fin.snoc (Fin.init j) (j (Fin.last k) + 1) : Bits (Fin (k + 1))) ≠ j :=
  fun h => by simpa using congrFun h (Fin.last k)
theorem toL_flip {k} (j : Bits (Fin (k + 1))) :
    toL _ (Fin.snoc (Fin.init j) (j (Fin.last k) + 1)) = (!decide (j (Fin.last k) = 1)) :: toL k (Fin.init j) := by
  rcases f2 (j (Fin.last k)) with x | x <;> simp [toL, x]
theorem card_le_of {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (f : α → β) (h : ∀ a, p a → q (f a)) (i : ∀ a b, p a → p b → f a = f b → a = b) : #{a | p a} ≤ #{b | q b} :=
  card_le_card_of_injOn f (fun a ha => by simpa using h a (by simpa using ha))
    fun a ha b hb => i a b (by simpa using ha) (by simpa using hb)
theorem seeds_le {m h} (e : m + 1 + h = D) (hT : ∀ k < m, ∀ p s, T k p s = w.G (k + 1) (s + idx p) + orth s) (hid : Idx m) :
    #{sib | ∀ j, j ≠ hid → (form D hD).Fits w Γ h (toL _ j) (Count.regrown T hid sib j + idx j)} ≤ ways (form D hD) w Γ (toL _ hid) := by
  induction m generalizing h with
  | zero =>
    rw [toL, ways, toL, ways, one_mul, show (form D hD).D - [].length - 1 = h by simp [form]; omega]
    refine card_le_of (fun sib => sib 0 + idx (Fin.snoc (Fin.init hid) (hid (Fin.last 0) + 1) : Idx 0)) (fun sib hs => ?_)
      fun a b _ _ e => funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; simpa using e
    have := hs _ (flip_ne hid)
    rw [toL_flip] at this
    have n : ¬ (Fin.snoc (Fin.init hid) (hid 0 + 1) : Idx 0) = hid := flip_ne hid
    simpa [Count.regrown, regrowTree, n, toL] using this
  | succ m ih =>
    rw [toL, ways, length_toL, show (form D hD).D - (m + 1) - 1 = h by simp [form]; omega]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (ih (h := h + 1) (by omega) (fun k hk => hT k (by omega)) (Fin.init hid)))
    rw [Form.fit, ← card_product, ← filter_product, univ_product_univ]
    refine card_le_of (fun sib => (Fin.init sib, sib (Fin.last _) +
      idx (Fin.snoc (Fin.init hid) (hid (Fin.last _) + 1) : Idx (m + 1)))) (fun sib hs => ?_) fun a b _ _ e => by
        simp only [Prod.mk.injEq, add_left_inj] at e
        rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, e.1, e.2]
    refine ⟨fun p hp b => ?_, ?_⟩
    · let j : Idx (m + 1) := Fin.snoc p (if b then 1 else 0)
      have e1 : Fin.init j = p := Fin.init_snoc _ _
      have e2 : decide (j (Fin.last _) = 1) = b := by cases b <;> simp [j]
      have n : j ≠ hid := fun x => hp (by rw [← x, e1])
      have := hs j n
      rw [toL, e1] at this
      rw [← e2, step_toL p _ j e1 (hT m (by omega) _ _)]
      convert this using 2
      simp [Count.regrown, regrowTree, split, n, e1, hp, val_ite]
    · have := hs _ (flip_ne hid)
      rw [toL_flip] at this
      simpa [Count.regrown, regrowTree, flip_ne hid] using this
/-- The valid openings of an AES tree are at most those that `opens` counts. -/
theorem openings_le {n} {hD : n + 1 ≤ 128} (hT : ∀ k < n, ∀ p s, T k p s = w.G (k + 1) (s + idx p) + orth s)
    {com : Idx n → Blk → Com} (hc : ∀ j s, com j s = w.C (s + idx j)) (c : Idx n → Com) :
    ∃ Γ, (Count.openings T com c).ncard ≤ (form _ hD).opens w Γ (n + 1) [] := by
  refine ⟨extend (toL _) c fun _ => c 0, ?_⟩
  set Γ := extend (toL _) c fun _ => c 0
  have := sum_ways (F := form _ hD) (w := w) (Γ := Γ) (h := n + 1) (π := []) (by simp [form])
  simp only [List.append_nil, ways, one_mul] at this
  have e : (Count.openings T com c).ncard = ∑ hid, #{sib | (hid, sib) ∈ Count.openings T com c} := by
    rw [Set.ncard_eq_toFinset_card', ← Set.filter_mem_univ_eq_toFinset, card_filter, Fintype.sum_prod_type]
    simp only [card_filter]
  rw [← this, e]
  refine le_trans ?_ (sum_le_sum_of_subset (s := univ.image (toL (n + 1))) fun ρ h => by
    obtain ⟨j, _, rfl⟩ := mem_image.1 h; simp [mem_paths])
  rw [sum_image (toL_inj _).injOn]
  refine sum_le_sum fun hid _ => le_trans (card_le_of id (fun o ho j n => ?_) fun _ _ _ _ => id) (seeds_le (h := 0) rfl hT hid)
  rw [Form.Fits, ← hc, id, ho j n]; exact ((toL_inj _).extend_apply _ _ _).symm
end Vrf.Vole.Aes
