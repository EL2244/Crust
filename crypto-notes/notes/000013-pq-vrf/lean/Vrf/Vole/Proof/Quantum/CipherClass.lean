import Vrf.Vole.Statement.QuantumCipher
import Vrf.Vole.Proof.Quantum.WholeMarks
import Vrf.Vole.Proof.Quantum.CipherPlant
/-! # No five seeds of a node give the same commitments, but for few ciphers -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function Plant
open Finset hiding pi
open scoped ENNReal
section Redraw
variable {Ω A T Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T] {ρ : ℝ≥0∞} (re : A → T → Ω ≃ Ω)
theorem mean_redraw (a : A) (f : Ω → ℝ≥0∞) : mean (unif Ω) f = mean (unif Ω) fun g => mean (unif T) fun t => f (re a t g) := by
  rw [mean_comm]; simp only [mean_unif_equiv (re a _) f, mean_const]
/-- As all_le and fib_rare, where an entry is drawn anew by a bijection. -/
theorem all_le' (E : A → Ω → Prop) (s : Finset A) (h : ∀ a ∈ s, ∀ g, mean (unif T) (fun v => ind (E a (re a v g))) ≤ ρ)
    (apart : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ g v, E a (re b v g) → E a g) :
    mean (unif Ω) (fun g => ind (∀ a ∈ s, E a g)) ≤ ρ ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp [ind]
  | insert a s n ih =>
    rw [mean_redraw re a, card_insert_of_notMem n, pow_succ]
    refine le_trans (mean_mono _ (g' := fun g => ind (∀ b ∈ s, E b g) * ρ) fun g _ => ?_) ?_
    · refine le_trans (mean_mono _ (g' := fun v => ind (∀ b ∈ s, E b g) * ind (E a (re a v g))) fun v _ => ?_) ?_
      · rw [← ind_and]
        exact ind_mono fun e => ⟨fun b hb => apart b (mem_insert_of_mem hb) a (mem_insert_self ..) (fun e => n (e ▸ hb)) g v
          (e b (mem_insert_of_mem hb)), e a (mem_insert_self ..)⟩
      · rw [mean_mul]; exact mul_le_mul_right (h a (mem_insert_self ..) g) _
    · rw [mean_mul_const]
      exact mul_le_mul_left (ih (fun b hb => h b (mem_insert_of_mem hb)) fun b hb c hc =>
        apart b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)) _
theorem fib_rare' [Fintype A] (f : Ω → A → Y) (G : Ω → Prop) (hG : ∀ g a v, G (re a v g) → G g)
    (hf : ∀ g a b v, a ≠ b → f (re b v g) a = f g a)
    (hit : ∀ g a y, G g → mean (unif T) (fun v => ind (f (re a v g) a = y)) ≤ ρ) (B : ℕ) :
    mean (unif Ω) (fun g => ind (G g ∧ ¬ Fib (f g) B)) ≤ (Fintype.card A).choose (B + 1) * ρ ^ B := by
  refine (mean_ind_mono _ (E' := fun g => ∃ s ∈ powersetCard (B + 1) (univ : Finset A), G g ∧ ∀ a ∈ s, ∀ b ∈ s, f g a = f g b)
    ?_).trans ((mean_ind_exists_le ..).trans ?_)
  · rintro g _ ⟨e, n⟩
    obtain ⟨y, hy⟩ := not_forall.1 n
    obtain ⟨s, sub, c⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 hy))
    exact ⟨s, mem_powersetCard.2 ⟨subset_univ _, c⟩, e, fun a ha b hb => (mem_filter.1 (sub ha)).2.trans (mem_filter.1 (sub hb)).2.symm⟩
  rw [← card_univ, ← card_powersetCard, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun s hs => ?_
  have c := (mem_powersetCard.1 hs).2
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #s by omega)
  have := all_le' re (fun b g => G g ∧ f g b = f g a) (s.erase a) (ρ := ρ) (fun b hb g => by
    by_cases e : G g
    · exact (mean_ind_mono _ fun v _ h => h.2.trans (hf g a b v (ne_of_mem_erase hb).symm)).trans (hit g b _ e)
    · exact mean_le _ fun v _ => (ind_neg fun h => e (hG _ _ _ h.1)).trans_le zero_le) fun b _ c hc n g v h =>
    ⟨hG _ _ _ h.1, by rw [← hf g b c v n, h.2, hf g a c v (ne_of_mem_erase hc).symm]⟩
  rw [card_erase_of_mem ha, c] at this
  exact (mean_ind_mono _ fun g _ h b hb => ⟨h.1, h.2 b (mem_of_mem_erase hb) a ha⟩).trans this
theorem mean_inj [Fintype Y] [Nonempty Y] {f : T → Y} (h : Injective f) (φ : Y → ℝ≥0∞) :
    mean (unif T) (fun t => φ (f t)) ≤ Fintype.card Y / Fintype.card T * mean (unif Y) φ := by
  rw [mean_unif, mean_unif, ← sum_image (s := univ) (f := φ) fun _ _ _ _ e => h e, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc (Fintype.card Y : ℝ≥0∞), ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  exact mul_le_mul_right (sum_le_sum_of_subset (subset_univ _)) _
end Redraw
section Turn
variable {M : Type} (S : Finset M)
/-- Moves the blocks z to the blocks t outside S. -/
def turn : (n : ℕ) → (Fin n → M) → (Fin n → {x // x ∉ S}) → Equiv.Perm M
  | 0, _, _ => 1
  | n + 1, z, t => Equiv.swap (z 0) (t 0) * turn n (Fin.tail z) (Fin.tail t)
theorem turn_fix {n z t x} (hx : x ∈ S) (h : ∀ i, x ≠ z i) : turn S n z t x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turn, Equiv.Perm.mul_apply, ih (z := Fin.tail z) fun i => h _, Equiv.swap_apply_of_ne_of_ne (h 0) fun e : x = t 0 => (t 0).2 (e ▸ hx)]
theorem turn_inj {n z} (hz : Injective z) (hS : ∀ i, z i ∈ S) : Injective fun t i => turn S n z t (z i) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro t t' e
    have top (t) : turn S (n + 1) z t (z 0) = t 0 := by
      rw [turn, Equiv.Perm.mul_apply, turn_fix S (z := Fin.tail z) (hS 0) fun i c => Fin.succ_ne_zero i (hz c).symm, Equiv.swap_apply_left]
    have e0 : t 0 = t' 0 := Subtype.ext ((top t).symm.trans ((congrFun e 0).trans (top t')))
    have := ih (z := Fin.tail z) (fun _ _ c => Fin.succ_injective _ (hz c)) (fun _ => hS _) (a₁ := Fin.tail t) (a₂ := Fin.tail t')
      (funext fun i => by
        have := congrFun e i.succ
        simp only [turn, Equiv.Perm.mul_apply, e0] at this
        exact Equiv.injective _ this)
    rw [← Fin.cons_self_tail t, ← Fin.cons_self_tail t', e0, this]
end Turn

namespace CipherTree
variable (F : CipherTree)
abbrev Slot := F.P × Bool ⊕ F.Leaf × Fin F.nb
abbrev Cip := Fam F.Seed F.A
def out (E : F.Cip) (d : F.A × F.B) (s : F.Seed) (x : F.Slot) : F.Seed := E (s, d.1) (F.blk (d.2, F.ctr x))
/-- The table with nodes and leaves from the cipher E, for the short salts sh. -/
def merge (sh : F.z.Salt → F.A × F.B) (E : F.Cip) (g : Tab (S := F.S) F.X F.R) : Tab (S := F.S) F.X F.R
  | .node σ p s => (F.out E (sh σ) s (.inl (p, false)), F.out E (sh σ) s (.inl (p, true)))
  | .leaf σ i j s => F.cut i fun n => F.out E (sh σ) s (.inr (⟨i, j⟩, n))
  | z => g z
def under (E : F.Cip) (d : F.A × F.B) (t : Tr F.P F.Leaf) : F.Seed → List F.Com :=
  t.coms (fun p s => (F.out E d s (.inl (p, false)), F.out E d s (.inl (p, true)))) fun x s => (F.cut x.1 fun n => F.out E d s (.inr (x, n))).1
theorem below_merge (sh E g σ t) : Whole.below (F.merge sh E g) σ t = F.under E (sh σ) t := rfl
def Good (E : F.Cip) : Prop := ∀ d, Fib (F.under E d F.tree.1) 4 ∧ Fib (F.under E d F.tree.2) 4
/-- The counters of the tree. -/
def used : Finset F.Slot := ((F.tree.1.nodes ++ F.tree.2.nodes).toFinset ×ˢ univ).disjSum univ
theorem card_leaf : Fintype.card F.Leaf = (F.tree.1.leaves ++ F.tree.2.leaves).length := by
  rw [← List.toFinset_card_of_nodup F.formed.1, ← card_univ]
  exact congrArg _ (eq_univ_of_forall fun x => List.mem_toFinset.2 (F.formed.2.1 x)).symm
theorem card_used : #F.used ≤ F.blocks := by
  have a := F.tree.1.nodes_succ; have b := F.tree.2.nodes_succ
  have c := List.toFinset_card_le (F.tree.1.nodes ++ F.tree.2.nodes)
  simp only [used, card_disjSum, card_product, card_univ, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, card_leaf, blocks,
    List.length_append] at c ⊢
  nlinarith
def spots (b : F.B) : Finset F.Seed := F.used.image fun x => F.blk (b, F.ctr x)
/-- The outputs at the counters x under the seed a are drawn anew. -/
def redo (d : F.A × F.B) {n : ℕ} (x : Fin n → F.Slot) (a : F.Seed) (t : Fin n → {y // y ∉ F.spots d.2}) : F.Cip ≃ F.Cip :=
  let τ := turn (F.spots d.2) n (fun i => F.blk (d.2, F.ctr (x i))) t
  ⟨fun E => update E (a, d.1) (E (a, d.1) * τ), fun E => update E (a, d.1) (E (a, d.1) * τ⁻¹), fun E => by simp, fun E => by simp⟩
variable {F}
theorem out_redo {d n} {x : Fin n → F.Slot} {a t E s y} (hy : y ∈ F.used) (h : s = a → ∀ i, y ≠ x i) :
    F.out (F.redo d x a t E) d s y = F.out E d s y := by
  by_cases e : s = a
  · subst e
    simp only [out, redo, Equiv.coe_fn_mk, update_self, Equiv.Perm.mul_apply]
    exact congrArg _ (turn_fix _ (mem_image_of_mem _ hy) fun i c => h rfl i (F.ctr.injective (Prod.mk.inj (F.blk.injective c)).2))
  · simp only [out, redo, Equiv.coe_fn_mk]; rw [update_of_ne fun c => e (Prod.mk.inj c).1]
variable (big : F.blocks < Fintype.card F.Seed)
include big
theorem card_free (b) : (Fintype.card F.Seed : ℝ) - F.blocks ≤ Fintype.card {y // y ∉ F.spots b} := by
  have := (card_image_le (s := F.used) (f := fun x => F.blk (b, F.ctr x))).trans F.card_used
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_sub (card_le_univ _)]
  exact sub_le_sub_left (by exact_mod_cast this) _
theorem free_ne (b) : Nonempty {y // y ∉ F.spots b} := by
  have := card_free big b
  have h : (F.blocks : ℝ) < Fintype.card F.Seed := by exact_mod_cast big
  exact Fintype.card_pos_iff.1 (by exact_mod_cast (show (0 : ℝ) < Fintype.card {y // y ∉ F.spots b} by linarith))
theorem redo_hit (d) {n} {x : Fin n → F.Slot} (hx : Injective x) (hu : ∀ i, x i ∈ F.used) (a E) (φ : (Fin n → F.Seed) → ℝ≥0∞) :
    haveI := free_ne big d.2
    mean (unif _) (fun t => φ fun i => F.out (F.redo d x a t E) d a (x i)) ≤
      .ofReal ((Fintype.card F.Seed / (Fintype.card F.Seed - F.blocks)) ^ n) * mean (unif _) φ := by
  haveI := free_ne big d.2
  have h : (F.blocks : ℝ) < Fintype.card F.Seed := by exact_mod_cast big
  refine (mean_inj (f := fun t i => F.out (F.redo d x a t E) d a (x i)) (fun t t' e => turn_inj (F.spots d.2)
    (z := fun i => F.blk (d.2, F.ctr (x i))) (fun _ _ c => hx (F.ctr.injective (Prod.mk.inj (F.blk.injective c)).2))
    (fun i => mem_image_of_mem _ (hu i)) (funext fun i => (E (a, d.1)).injective (by simpa [out, redo] using congrFun e i))) φ).trans
    (mul_le_mul_left ?_ _)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by have := Fintype.card_pos (α := {y // y ∉ F.spots d.2}); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [← div_pow]
  gcongr
  exact card_free big _
theorem rare_under (d) (t : Tr F.P F.Leaf) (n : t.nodes.Nodup) (sub : ∀ p ∈ t.nodes, p ∈ F.tree.1.nodes ++ F.tree.2.nodes) :
    let M : ℝ := Fintype.card F.Seed - F.blocks
    mean (unif F.Cip) (fun E => ind (¬ Fib (F.under E d t) 4)) ≤ (Fintype.card F.Seed).choose 5 *
      (t.leaves.length * ENNReal.ofReal ((Fintype.card F.Seed / M) ^ F.nb / Fintype.card F.Com) ^ 4 +
        t.nodes.length * ENNReal.ofReal (16 / M ^ 2) ^ 4) := by
  intro M
  haveI := free_ne big d.2
  have h : (0 : ℝ) < M := by have : (F.blocks : ℝ) < Fintype.card F.Seed := by exact_mod_cast big
                             simp only [M]; linarith
  have ul (x n) : Sum.inr (x, n) ∈ F.used := by simp [used]
  induction t with
  | leaf x =>
    refine le_trans (mean_ind_mono _ fun E _ h => ⟨trivial, h⟩) ((fib_rare' (ρ := .ofReal ((Fintype.card F.Seed / M) ^ F.nb / Fintype.card F.Com))
      (F.redo d fun n => .inr (x, n)) (fun E => F.under E d (.leaf x))
      (fun _ => True) (fun _ _ _ _ => trivial) (fun E a b v e => ?_) (fun E a y _ => ?_) 4).trans (le_of_eq ?_))
    · simp only [under, Tr.coms, out_redo (ul _ _) fun c => (e c).elim]
    · refine (redo_hit big d (fun _ _ e => by simpa using e) (fun _ => ul _ _) a E fun v => ind ([(F.cut x.1 v).1] = y)).trans ?_
      rw [← mean_map (unif _) (F.cut x.1) fun t => ind ([t.1] = y), F.even, mean_unif_prod, div_eq_mul_one_div (_ ^ _),
        ENNReal.ofReal_mul (by positivity)]
      simp only [mean_const]
      exact mul_le_mul_right (by simpa using mean_unif_card (k := 1) (s := {y.headI}) (fun a e => by simp [← e]) (by simp)) _
    · simp [Tr.leaves, Tr.nodes]
  | node p l r hl hr =>
    rw [Tr.nodes, List.cons_append, List.nodup_cons, List.mem_append, not_or] at n
    have up (b) : Sum.inl (p, b) ∈ F.used := by simpa [used] using List.mem_append.1 (sub p (by simp [Tr.nodes]))
    let x : Fin 2 → F.Slot := ![.inl (p, false), .inl (p, true)]
    have low (t : Tr F.P F.Leaf) (m : p ∉ t.nodes) (s : ∀ q ∈ t.nodes, q ∈ F.tree.1.nodes ++ F.tree.2.nodes) (E a v) :
        F.under (F.redo d x a v E) d t = F.under E d t := by
      have a1 (y n s) : F.out (F.redo d x a v E) d s (.inr (y, n)) = F.out E d s (.inr (y, n)) :=
        out_redo (ul _ _) fun _ i => by fin_cases i <;> simp [x]
      simp only [under, a1]
      refine Tr.coms_congr _ _ fun q mq => funext fun s' => ?_
      have a2 (b) : F.out (F.redo d x a v E) d s' (.inl (q, b)) = F.out E d s' (.inl (q, b)) :=
        out_redo (by simpa [used] using List.mem_append.1 (s q mq)) fun _ i => by
          have : q ≠ p := fun e => m (e ▸ mq)
          fin_cases i <;> simp [x, this]
      rw [a2, a2]
    have sl := fun q (m : q ∈ l.nodes) => sub q (by simp [Tr.nodes, m])
    have sr := fun q (m : q ∈ r.nodes) => sub q (by simp [Tr.nodes, m])
    have node (E a) : F.under E d (.node p l r) a = F.under E d l (F.out E d a (x 0)) ++ F.under E d r (F.out E d a (x 1)) := rfl
    have top := fib_rare' (ρ := .ofReal (16 / M ^ 2)) (F.redo d x) (fun E => F.under E d (.node p l r))
      (fun E => Fib (F.under E d l) 4 ∧ Fib (F.under E d r) 4)
      (fun E a v h => by rwa [low l n.1.1 sl, low r n.1.2 sr] at h) (fun E a b v e => by
        rw [node, node, low l n.1.1 sl, low r n.1.2 sr, out_redo (y := x 0) (up _) fun c => (e c).elim,
          out_redo (y := x 1) (up _) fun c => (e c).elim])
      (fun E a y g => by
        simp only [node, low l n.1.1 sl, low r n.1.2 sr]
        refine (redo_hit big d (fun i j e => by fin_cases i <;> fin_cases j <;> simp_all [x]) (fun i => by fin_cases i <;> exact up _) a E
          fun v => ind (F.under E d l (v 0) ++ F.under E d r (v 1) = y)).trans ?_
        rw [← mean_unif_congr (piFinTwoEquiv fun _ => F.Seed).symm]
        refine (mul_le_mul_right (Tr.pair_le g.1 g.2 y) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        have : (Fintype.card F.Seed : ℝ) ≠ 0 := by simp
        congr 1; simp only [M] at h ⊢; field_simp) 4
    refine (mean_ind_mono _ (E' := fun E => (¬ Fib (F.under E d l) 4 ∨ ¬ Fib (F.under E d r) 4) ∨
      (Fib (F.under E d l) 4 ∧ Fib (F.under E d r) 4) ∧ ¬ Fib (F.under E d (.node p l r)) 4) fun g _ h => by tauto).trans
      ((mean_ind_or_le ..).trans ((add_le_add ((mean_ind_or_le ..).trans
        (add_le_add (hl n.2.of_append_left sl) (hr n.2.of_append_right sr))) top).trans_eq ?_))
    simp only [Tr.leaves, Tr.nodes, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
theorem good_rare : mean (unif F.Cip) (fun E => ind (¬ F.Good E)) ≤ .ofReal F.classes := by
  have h : (0 : ℝ) < Fintype.card F.Seed - F.blocks := by
    have : (F.blocks : ℝ) < Fintype.card F.Seed := by exact_mod_cast big
    linarith
  refine (mean_ind_mono _ (E' := fun E => ∃ d, ¬ Fib (F.under E d F.tree.1) 4 ∨ ¬ Fib (F.under E d F.tree.2) 4)
    fun g _ n => by simpa only [Good, not_and_or, not_forall] using n).trans ((mean_some_le _ fun d => (mean_ind_or_le ..).trans
      (add_le_add (rare_under big d _ F.formed.2.2.of_append_left fun _ => List.mem_append_left _)
        (rare_under big d _ F.formed.2.2.of_append_right fun _ => List.mem_append_right _))).trans ?_)
  have le (t : Tr F.P F.Leaf) : (t.nodes.length : ℝ≥0∞) ≤ t.leaves.length := by exact_mod_cast (Nat.le_succ _).trans_eq t.nodes_succ
  rw [classes, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    List.length_append, Nat.cast_add]
  grw [le, le]
  exact le_of_eq (by ring)
end CipherTree
end Vrf.Vole
