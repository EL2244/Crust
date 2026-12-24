import Vrf.Vole.AesHide.Proof.Clean
/-! # The hidden cells fit, but for a small chance over the values that are drawn last -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {σ : Type} {ν : ℕ}

theorem forall_cells {m : Made P} {k r} {Q : Cell P → Prop} : (∀ a ∈ m.cells k r, Q a) ↔ Q (.hash (.coins m.σ m.δ) k) ∧
    Q (.whole m.h m.plan.1) ∧ (∀ j, Q (.hi k (num (caddr P j)) (m.coin r j))) ∧ (∀ j, Q (.lo (m.key j) (m.arg j) (m.ans r j))) ∧
    ∀ i, Q (.hash (.delta m.h i) (m.plan.2 i)) := by
  simp only [Made.cells, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, mem_toList, mem_univ,
    forall_const, and_assoc]
theorem pairwise_univ {ι β : Type} [Fintype ι] {f : ι → β} {r : β → β → Prop} (h : ∀ i j, i ≠ j → r (f i) (f j)) :
    ((univ : Finset ι).toList.map f).Pairwise r := List.pairwise_map.2 ((nodup_toList _).imp (h _ _))
theorem own_far (ok : P.Ok) {m : Made P} {k r} (inj : Injective m.key) (c : Injective (m.coin r)) (h : m.h ≠ k) :
    (m.cells k r).Pairwise Cell.Far := by
  simp only [Made.cells, List.cons_append, List.pairwise_cons, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    List.pairwise_append, Cell.Far, implies_true, and_true, true_and]
  refine ⟨fun _ _ e => (nomatch e), fun _ _ => h, ⟨pairwise_univ fun i j e _ => ⟨(caddr_inj ok).ne e, c.ne e⟩,
    pairwise_univ fun i j e a => (e (inj a)).elim⟩, pairwise_univ fun i j e a => e ?_⟩
  cases a; rfl
theorem cross_far {x x' : Full P} (b : x.1.Beside x'.1) (a : Ahead x x') (p : Past x.1 x') (h : x.1.h ≠ x'.2.1) (h' : x.2.1 ≠ x'.1.h) :
    ∀ c ∈ x.cells, ∀ c' ∈ x'.cells, c.Far c' := by
  simp only [Full.cells, forall_cells, Cell.Far, implies_true, and_true, true_and]
  refine ⟨⟨fun e => b.2.1 (by injection e), fun _ e => (nomatch e)⟩, ⟨b.1, fun _ => h⟩, fun _ => ⟨h', fun _ e => (a.1 e).elim⟩,
    fun j j' e => ⟨b.2.2.1 j j' e, ?_⟩, fun _ => ⟨fun e => (nomatch e), fun _ e => b.1 (by injection e)⟩⟩
  rcases j with q | j
  · rcases j' with q' | j'
    · exact b.2.2.2 q q' e
    · exact ans_inr .. ▸ p q j' e
  · exact ans_inr .. ▸ a.2 j j' e
theorem cell_hash {e : Σ z, V P z} {z v} (h : cell e = .hash z v) : e.1 = .inl z := by
  rcases e with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
  · cases h; rfl
  all_goals cases f <;> cases h
theorem apart_of_clean (ok : P.Ok) (pos : 0 < ν) {u : State P σ} {D} (G : Good u D) (few : ¬ Crowded ν u.ms) (ng : ¬ u.Guessed (2 * ν))
    {xs : List (Full P)} (e : xs.map (·.1) = u.ms) (c : Clean D (u.ms.map Made.h) [] xs) : Apart D (xs.flatMap Full.cells) := by
  have mem {x} (hx : x ∈ xs) : x.1 ∈ u.ms := e ▸ List.mem_map_of_mem hx
  have ne {x x'} (hx : x ∈ xs) (hx' : x' ∈ xs) : x'.1.h ≠ x.2.1 := fun a =>
    (c.1 x hx).1.2.1 (List.mem_append_right _ (a ▸ List.mem_map_of_mem (mem hx')))
  refine ⟨List.pairwise_flatMap.2 ⟨fun x hx => own_far ok (G.valid _ (mem hx)).1.keys (c.1 x hx).1.1 (ne hx hx), ?_⟩, fun a ha => ?_⟩
  · have b : xs.Pairwise fun x x' => x.1.Beside x'.1 := List.pairwise_map.1 (e ▸ G.beside)
    exact (b.and c.2).imp_of_mem fun hx hx' h => cross_far h.1 h.2.1 h.2.2 (ne hx' hx) (ne hx hx').symm
  · obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    have o := (c.1 x hx).1
    refine (forall_cells (Q := fun a => ∀ e ∈ D, a.Far (cell e))).2
      ⟨fun d hd => ?_, fun d hd => ?_, fun j d hd => ?_, fun j d hd => ?_, fun i d hd => ?_⟩ a ha <;>
      cases hc : cell d <;> simp only [Cell.Far]
    · exact fun a => miss_coins G pos ng (mem hx) hd (a ▸ cell_hash hc)
    · exact fun a => (G.clear _ (mem hx) d hd).1 _ _ (a ▸ hc)
    · rcases d with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
      · cases hc
      all_goals cases f <;> cases hc
    · exact fun a => (o.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, by rw [hc, a]⟩))).elim
    · rcases d with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
      · cases hc
      all_goals cases f <;> cases hc
    · intro a
      have := miss_lo G few ng (mem hx) hd hc
      refine ⟨this.1 j a, ?_⟩
      rcases j with q | j
      · exact this.2 q a
      · rw [ans_inr]
        exact fun b => o.2.2 j (List.mem_dedup.2 (List.mem_filterMap.2 ⟨d, hd, by rw [hc]; simp [a, b]⟩))
    · exact fun a => (G.clear _ (mem hx) d hd).2 i (a ▸ cell_hash hc)
theorem last_le (ok : P.Ok) (pos : 0 < ν) {u : State P σ} {D} (G : Good u D) (few : ¬ Crowded ν u.ms) {N n : ℕ} (hN : D.length ≤ N)
    (hn : u.ms.length ≤ n) : loss (2 * ν) u D ≤ (u.ms.map Made.clash).sum + lastErr P ν N n := by
  unfold loss
  split
  · exact zero_le
  next ng =>
  rw [if_neg G.whole, mean_hiddenAll]
  have inj (m) (hm : m ∈ u.ms) := (G.valid m hm).1.keys
  have us (k) : users u.ms k ≤ ν := not_lt.1 fun c => few ⟨k, c⟩
  refine (mean_ind_mono _ fun xs hx h c => h (apart_of_clean ok pos G few (not_or.1 ng).2 (drawAll_fst _ xs hx) c)).trans
    ((clean_le D _ (ν := ν) u.ms [] hn (by simp) inj fun k => by simpa [users] using us k).trans ?_)
  have l := load_le D inj us
  have s (c : ℝ≥0∞) (l : List (Made P)) : (l.map fun m => m.clash + c + (load D m + keys P * ν : ℕ) / 2 ^ 128).sum =
      (l.map Made.clash).sum + (((l.map (load D)).sum + l.length * (keys P * ν) : ℕ) / 2 ^ 128 + l.length * c) := by
    induction l with
    | nil => simp
    | cons m l ih => 
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      generalize (2 ^ 128 : ℝ≥0∞) = X
      simp only [div_eq_mul_inv]; push_cast; ring
  rw [s, lastErr, List.length_map]
  refine add_le_add le_rfl (add_le_add (ENNReal.div_le_div_right ?_ _) ?_)
  · have := Nat.mul_le_mul_left ν hN; have := Nat.mul_le_mul_right (keys P * ν) hn
    exact_mod_cast (by nlinarith : (u.ms.map (load D)).sum + u.ms.length * (keys P * ν) ≤ ν * (N + n * keys P))
  · rw [mul_div_assoc]
    exact mul_le_mul' (Nat.cast_le.2 hn) (ENNReal.div_le_div_right (by exact_mod_cast (by omega)) _)
end Vrf.Vole.Cipher
