import Vrf.Vole.AesHide.Proof.Quantum.Api
import Vrf.Vole.AesHide.Proof.KeepNew
/-! # Keys, arguments and answers of the hidden entries, and how they move -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params}

theorem mean_swap₂ {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (s : β → α) (φ : α → β → β)
    (h : ∀ a b, s (φ a b) = a) (h' : ∀ a b, φ (s b) (φ a b) = b) (f : α → β → ℝ≥0∞) :
    (mean (unif α) fun a => mean (unif β) fun b => f a (φ a b)) = mean (unif β) fun b => f (s b) b := by
  rw [← mean_swap s φ h h']; simp only [h]
theorem mean_bump {α β : Type} [Fintype α] [AddCommGroup α] [Fintype β] [Nonempty β] (two : ∀ a : α, a + a = 0) (s : β → α)
    (τ : α → β → β) (h : ∀ t b, s (τ t b) = s b + t) (h' : ∀ t b, τ t (τ t b) = b) (f : α → β → ℝ≥0∞) :
    (mean (unif α) fun a => mean (unif β) fun b => f a (τ (a + s b) b)) = mean (unif β) fun b => f (s b) b :=
  have e a b : s (τ (a + s b) b) = a := by rw [h, add_comm a, ← add_assoc, two, zero_add]
  mean_swap₂ s (fun a b => τ (a + s b) b) e (fun a b => by rw [e, add_comm (s b), h']) f

def lo (k x y : Blk) (u : Ω P) : Ω P := (u.1, update u.2.1 k (Equiv.swap (u.2.1 k x) y * u.2.1 k), u.2.2)
def hi (k : Dg) (x y : Blk) (u : Ω P) : Ω P := (u.1, u.2.1, update u.2.2 k (Equiv.swap (u.2.2 k x) y * u.2.2 k))
/-- The exchange of two inputs under one key of AES-128. -/
def sw (k x t : Blk) : Ω P := (fun _ => 0, update 1 k (Equiv.swap x t), fun _ => 1)
theorem mul_sw (u : Ω P) (k x t) : u * sw k x t = lo k x (u.2.1 k t) u := by
  refine Ω.ext' (fun _ => add_zero _) (fun k' => ?_) fun _ => mul_one _
  by_cases e : k' = k
  · subst e; simp only [mul_def, sw, lo, update_self, Equiv.mul_swap_eq_swap_mul]
  · simp only [mul_def, sw, lo, update_of_ne e, Pi.one_apply, mul_one]
theorem swap_back (π : Equiv.Perm Blk) (x y) : Equiv.swap ((Equiv.swap (π x) y * π) x) (π x) * (Equiv.swap (π x) y * π) = π := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_comm y, Equiv.swap_mul_self_mul]
theorem hi_at (k x y) (u : Ω P) : (hi k x y u).2.2 k x = y := by simp [hi]
theorem hi_back (k x y) (u : Ω P) : hi k x (u.2.2 k x) (hi k x y u) = u := by
  simp only [hi, update_self, update_idem, swap_back, update_eq_self]

abbrev Draw (P : Params) := Open P × P.S.Draws
variable (D : Five) (w : Bits P.S.Wit)
def picked (u : Ω P) : Fin (2 ^ 32) × P.G.Chal := ((faker P).found (planOf (D 4) u)).getD ((0 : Fin (2 ^ 32)), 0)
def keyOf (u : Ω P) (j : Slot P) : Blk := u.2.2 (D 0) (num (addr P j))
variable (s : P.St)
/-- The simulated proof with no plan, which has the same entries. -/
def mk (c : P.G.Chal) (x : Draw P) (u : Ω P) : Made P := made (cover (some ∘ D) u) s w ((1, 0), x) 0 c
variable (x : Draw P) (u : Ω P)
theorem mk_key (c) : (mk D w s c x u).key = keyOf D u := funext fun _ => made_key ..
theorem on_key : (madeOn D s w x u).key = keyOf D u := funext fun _ => made_key ..
theorem plan_free (ω : Ω P) (pl pl' i i' c) : let m := made ω s w (pl, x) i c; let m' := made ω s w (pl', x) i' c
    m.arg = m'.arg ∧ m.ans = m'.ans ∧ m.coin = m'.coin := by
  refine ⟨funext fun j => ?_, funext₂ fun Y j => ?_, funext₂ fun Y j => ?_⟩
  · rcases j with p | p | e <;> simp only [Made.arg, Made.seed, made_o, made_c, made_δ, made_lab]
  · rcases j with p | p | e <;> simp only [Made.ans, Made.node, Made.seed, made_o, made_c, made_δ]
  · rcases j with p | p <;> simp only [Made.coin, made_o, made_c, made_δ]
theorem on_eq : madeOn D s w x u = made (cover (some ∘ D) u) s w (planOf (D 4) u, x) (picked D u).1 (picked D u).2 := rfl
theorem on_arg : (madeOn D s w x u).arg = (mk D w s (picked D u).2 x u).arg := on_eq D w s x u ▸ (plan_free ..).1
theorem on_ans : (madeOn D s w x u).ans = (mk D w s (picked D u).2 x u).ans := on_eq D w s x u ▸ (plan_free ..).2.1
theorem on_coin : (madeOn D s w x u).coin = (mk D w s (picked D u).2 x u).coin := on_eq D w s x u ▸ (plan_free ..).2.2
theorem key_inj (ok : P.Ok) : Injective (keyOf D u) := fun _ _ h => addr_inj ok ((u.2.2 _).injective h)

theorem regrow_same {Z H : Type} {V : Z → Type} {g g' : (z : Z) → V z} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} :
    ∀ n hid sib, (∀ t < n, ∀ j x, val g (T t j x) = val g' (T t j x)) → val g (regrowTree T n hid sib) = val g' (regrowTree T n hid sib)
  | 0, _, _, _ => rfl
  | n + 1, hid, sib, h => by
    funext j
    rw [← Fin.snoc_init_self j, val_regrow_succ, val_regrow_succ, regrow_same n _ _ fun t ht => h t (Nat.lt_succ_of_lt ht),
      h n (Nat.lt_succ_self n)]
def Slot.inner : Slot P → Prop | .inl _ => True | _ => False
def Slot.label : Slot P → Prop | .inr (.inr _) => True | _ => False
/-- An entry under another key does not move an argument. -/
theorem arg_lo (ok : P.Ok) (c) {j j' : Slot P} (h : j'.label → ¬ j.inner) (a y) :
    (mk D w s c x (lo (keyOf D u j) a y u)).arg j' = (mk D w s c x u).arg j' := by
  rcases j' with p | p | e
  · simp only [mk, Made.arg, Made.seed, made_o, made_c, made_δ]
  · simp only [mk, Made.arg, Made.seed, made_o, made_c, made_δ]
  simp only [Made.arg, mk, made_δ]
  rw [made_lab, made_lab]
  refine congrArg₂ _ (sum_congr rfl fun p _ => congrArg _ ?_) rfl
  refine sum_congr rfl fun i _ => congrFun (regrow_same _ _ _ fun t ht i x => ?_) i
  simp only [node, val_map, val_under]
  refine congrArg (· + _) (congrArg (fun π : Equiv.Perm Blk => π _) (update_of_ne (fun e => h trivial ?_) ..))
  obtain rfl := key_inj D u ok (a₁ := .inl ⟨p.1.1, t, ht⟩) e
  trivial
/-- A seed of the opening that shifts the argument. -/
theorem arg_shift (ex : P.G.Exact) (j : Slot P) : ∃ p, ∀ (ω : Ω P) s w plan i c t x,
    (made ω s w (plan, nudge p t x) i c).arg j = (made ω s w (plan, x) i c).arg j + t := by
  rcases j with p | p | e
  · refine ⟨⟨p.1, 0⟩, fun ω s w plan i c t x => ?_⟩
    simp only [Made.arg, Made.seed, made_o, made_c, made_δ, nudge_fst]
    rw [above_single, if_pos ⟨rfl, Nat.succ_pos _⟩]; abel
  · refine ⟨⟨p.1, 0⟩, fun ω s w plan i c t x => ?_⟩
    simp only [Made.arg, Made.seed, made_o, made_c, made_δ, nudge_fst]
    rw [above_single, if_pos ⟨rfl, Nat.succ_pos _⟩]; abel
  · obtain ⟨p, hp, top⟩ := exists_max_image (univ.filter fun p => P.G.g e.1 p ≠ 0) (fun p => p.1.2.val)
      (by obtain ⟨p, hp⟩ := ne_iff.1 (ex.used e.1); exact ⟨p, by simpa using hp⟩)
    refine ⟨p.1, fun ω s w plan i c t x => ?_⟩
    simp only [Made.arg, made_δ]
    rw [made_lab, made_lab, add_right_comm]
    congr 1
    have one : P.G.g e.1 p = 1 := (Vrf.Vole.F2_ne (mem_filter.1 hp).2).trans (zero_add 1)
    have ht : ∑ q, P.G.g e.1 q • (Pi.single p.1 t : Open P) q.1 = t := by
      rw [sum_eq_single p (fun q _ h => by rw [Pi.single_eq_of_ne fun a => h (Subtype.ext a), smul_zero]) (by simp), one]; simp
    refine Eq.trans ?_ (congrArg _ ht)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases z : P.G.g e.1 q = 0
    · simp [z]
    rw [← smul_add]
    congr 1
    have := row_add (tab ω) (node P (ω.1 (.salt s)) q.1.1) _ (part c q.1.1) q.1.2
      (fun u => (x.1 + Pi.single p.1 t : Open P) ⟨q.1.1, u⟩) (fun u => x.1 ⟨q.1.1, u⟩) fun u hu => by
        have l := top q (by simpa using z)
        rw [Pi.add_apply, Pi.single_eq_of_ne, add_zero]
        intro a
        have : u.val = p.1.2.val := congrArg (fun y : P.G.Pos => y.2.val) a
        have : u.val < q.1.2.val := hu
        omega
    exact move_over this
theorem single_twice {ι : Type} [DecidableEq ι] (f : ι → Blk) (i t) : f + Pi.single i t + Pi.single i t = f := by
  rw [add_assoc, ← Pi.single_add, blk_add_self, Pi.single_zero, add_zero]
theorem nudge_twice (p t) (x : Draw P) : nudge p t (nudge p t x) = x := Prod.ext (single_twice ..) rfl

/-- The draw that shifts the answer of the slot j. -/
def push : Slot P → Blk → Draw P × Rest P → Draw P × Rest P
  | .inl p, t, y => (nudge ⟨p.1, p.2.succ⟩ t y.1, y.2)
  | .inr (.inl p), t, y => (y.1, y.2.1, y.2.2.1 + Pi.single p t, y.2.2.2)
  | .inr (.inr e), t, y => (y.1, y.2.1, y.2.2.1, y.2.2.2 + Pi.single e t)
theorem push_twice (j t) (y : Draw P × Rest P) : push j t (push j t y) = y := by
  rcases j with p | p | e <;> simp only [push, nudge_twice, single_twice]
def rank : Slot P → WithTop ℕ | .inl p => p.2.val | _ => ⊤
variable (c : P.G.Chal) (t : Blk) (y : Draw P × Rest P)
theorem push_self (j) : (mk D w s c (push j t y).1 u).ans (push j t y).2 j = (mk D w s c y.1 u).ans y.2 j + t := by
  rcases j with p | p | e
  · simp only [push, mk, Made.ans, Made.node, Made.seed, leanHidden, made_o, made_c, made_δ, nudge_fst]
    rw [above_single, if_neg fun a => lt_irrefl _ a.2, add_zero, Pi.add_apply, Pi.single_eq_same]; abel
  · simp only [push, Made.ans, Pi.add_apply, Pi.single_eq_same]
  · simp only [push, Made.ans, Pi.add_apply, Pi.single_eq_same]
theorem push_coin (j) : (mk D w s c (push j t y).1 u).coin (push j t y).2 = (mk D w s c y.1 u).coin y.2 := by
  rcases j with p | p | e
  · funext k
    rcases k with i | k
    · simp only [push, mk, Made.coin, leanHidden, made_o, made_c, made_δ, nudge_fst, Pi.add_apply]
      rw [Pi.single_eq_of_ne, add_zero]
      intro a
      have : 0 = p.2.val + 1 := congrArg (fun y : P.G.Pos => y.2.val) a
      omega
    · simp only [push, Made.coin]
  all_goals (funext k; rcases k with i | k <;> simp only [push, Made.coin])
theorem push_arg {j j' : Slot P} (h : rank j' ≤ rank j) : (mk D w s c (push j t y).1 u).arg j' = (mk D w s c y.1 u).arg j' := by
  rcases j with p | p | e
  · rcases j' with p' | p'
    · have : p'.2.val ≤ p.2.val := WithTop.coe_le_coe.1 h
      simp only [push, mk, Made.arg, Made.seed, made_o, made_c, made_δ, nudge_fst]
      rw [above_single, if_neg fun a => by have := a.2; simp at this; omega, add_zero]
    · exact absurd h (by simp [rank])
  all_goals simp only [push]
theorem push_ans {j j' : Slot P} (h : rank j' ≤ rank j) (ne : j' ≠ j) :
    (mk D w s c (push j t y).1 u).ans (push j t y).2 j' = (mk D w s c y.1 u).ans y.2 j' := by
  rcases j with p | p | e
  · rcases j' with p' | p'
    · have : p'.2.val ≤ p.2.val := WithTop.coe_le_coe.1 h
      simp only [push, mk, Made.ans, Made.node, Made.seed, leanHidden, made_o, made_c, made_δ, nudge_fst, Pi.add_apply]
      rw [above_single, if_neg fun a => by have := a.2; simp at this; omega, add_zero, Pi.single_eq_of_ne, add_zero]
      rcases p with ⟨i, k⟩; rcases p' with ⟨i', k'⟩
      intro a
      obtain rfl : i' = i := congrArg Sigma.fst a
      have : k'.val + 1 = k.val + 1 := congrArg (fun y : P.G.Pos => y.2.val) a
      exact ne (by rw [Fin.ext (Nat.succ_injective this)])
    · exact absurd h (by simp [rank])
  · rcases j' with p' | p' | e'
    · simp only [push, Made.ans]
    · simp only [push, Made.ans, Pi.add_apply]; rw [Pi.single_eq_of_ne fun a => ne (by rw [a]), add_zero]
    · simp only [push, Made.ans]
  · rcases j' with p' | p' | e'
    · simp only [push, Made.ans]
    · simp only [push, Made.ans]
    · simp only [push, Made.ans, Pi.add_apply]; rw [Pi.single_eq_of_ne fun a => ne (by rw [a]), add_zero]

/-! ## Entries laid in a table -/
variable {J : Finset (Slot P)} {key arg arg' ans ans' : Slot P → Blk}
theorem lay_congr (h : ∀ j ∈ J, arg j = arg' j ∧ ans j = ans' j) : lay J key arg ans u = lay J key arg' ans' u := by
  refine Ω.ext' (fun _ => rfl) (fun k => ?_) fun _ => rfl
  simp only [lay]
  split
  · next e => rw [(h _ e.choose_spec.1).1, (h _ e.choose_spec.1).2]
  · rfl
theorem lay_insert (inj : Injective key) {j} (h : j ∉ J) :
    lay (insert j J) key arg ans u = lay J key arg ans (lo (key j) (arg j) (ans j) u) := by
  refine Ω.ext' (fun _ => rfl) (fun k => ?_) fun _ => rfl
  simp only [lay, lo]
  by_cases e : k = key j
  · subst e
    have a : ∃ j' ∈ insert j J, key j' = key j := ⟨j, mem_insert_self .., rfl⟩
    rw [dif_pos a, dif_neg fun ⟨j', m, e⟩ => h (inj e ▸ m), inj a.choose_spec.2, update_self]
  · rw [update_of_ne e]
    by_cases a : ∃ j' ∈ J, key j' = k
    · have b : ∃ j' ∈ insert j J, key j' = k := a.imp fun _ m => ⟨mem_insert_of_mem m.1, m.2⟩
      rw [dif_pos a, dif_pos b, inj (b.choose_spec.2.trans a.choose_spec.2.symm)]
    · rw [dif_neg a, dif_neg fun ⟨j', m, e'⟩ => (mem_insert.1 m).elim (fun r => e (r ▸ e'.symm)) fun m => a ⟨j', m, e'⟩]
end Vrf.Vole.Cipher
