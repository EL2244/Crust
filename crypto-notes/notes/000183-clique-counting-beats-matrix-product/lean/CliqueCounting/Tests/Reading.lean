import CliqueCounting.Model.WordRAM
import CliqueCounting.Statements

/-! # An algorithm has to read its input -/

namespace CliqueCounting

open Complexity.WordRAM Filter Finset

/-- In `t` steps a program reads at most `t` words of its input. -/
theorem exists_words_read (p : Program) (w : ℕ) (x : List ℕ) (t : ℕ) : ∃ Q : Finset ℕ, #Q ≤ t ∧
    ∀ x' : List ℕ, x'.length = x.length → (∀ i ∈ Q, x'[i]? = x[i]?) → p.run w x' [] t = p.run w x [] t := by
  induction t with
  | zero => exact ⟨∅, le_rfl, fun _ _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨Q, few, same⟩ := ih
    refine ⟨insert (match p[(p.run w x [] t).pc]? with | some (.input _ a) => ((p.run w x [] t).reg a).toNat | _ => 0) Q,
      (card_insert_le ..).trans (Nat.succ_le_succ few), fun x' length agree => ?_⟩
    obtain ⟨now, earlier⟩ := (forall_mem_insert ..).1 agree
    simp only [Program.run, same x' length earlier]
    revert now
    rcases p[(p.run w x [] t).pc]? with _ | instruction
    · exact fun _ => rfl
    · cases instruction <;> simp +contextual [Instr.exec, length]

/-- In `t` steps a machine looks at no more than `t` pairs of vertices. -/
theorem exists_pairs_read {M : Machine} {n t : ℕ} {G : SimpleGraph (Fin n)} {y : List ℕ} (h : M.Outputs (graphInput G) y t) :
    ∃ Q : Finset (ℕ × ℕ), #Q ≤ t ∧ ∀ (G' : SimpleGraph (Fin n)) y', M.Outputs (graphInput G') y' t →
      (∀ u v : Fin n, (u.val, v.val) ∈ Q → (G'.Adj u v ↔ G.Adj u v)) → y' = y := by
  obtain ⟨Q, few, same⟩ := exists_words_read M.program (M.wordLength (graphInput G)) (graphInput G) t
  refine ⟨Q.image fun i => ((i - 1) / n, (i - 1) % n), card_image_le.trans few, fun G' y' h' agree => ?_⟩
  have words : M.wordLength (graphInput G') = M.wordLength (graphInput G) := by simp only [Machine.wordLength, scale_graphInput]
  rw [Machine.Outputs, words] at h'
  rw [← h.2, ← h'.2, same _ (by simp only [length_graphInput])]
  rintro (_ | i) mem
  · rfl
  rcases lt_or_ge i (n * n) with lt | ge
  · obtain ⟨u, v, hu, hv⟩ : ∃ u v : Fin n, u = i / n ∧ v = i % n := ⟨Fin.divNat ⟨i, lt⟩, Fin.modNat ⟨i, lt⟩, rfl, rfl⟩
    rw [← Nat.div_add_mod' i n, ← hu, ← hv, getElem?_graphInput, getElem?_graphInput]
    classical exact congrArg some (if_congr (agree u v (mem_image.2 ⟨_, mem, by simp [hu, hv]⟩)) rfl rfl)
  · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;> rw [length_graphInput] <;> omega

/-- Join the first `k - 2` vertices to all others. There is no `k`-clique, but any further edge creates one, so the machine has to
look at every further pair. -/
theorem detection_is_quadratic : DetectionIsQuadratic := by
  rintro k hk α ⟨M, T, fast, detects⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine fast.le_exponent 9 (eventually_atTop.2 ⟨3 * k + 3, fun n large => ?_⟩)
  let core : Finset (Fin n) := (range k).attachFin fun i mem => by have := mem_range.1 mem; omega
  have mem_core {u : Fin n} : u ∈ core ↔ u < k := by simp [core]
  have card_core : #core = k := by simp [core]
  let G : SimpleGraph (Fin n) := .fromRel fun u _ => u < k
  have none : G.CliqueFree (k + 2) := fun s ⟨clique, size⟩ => by
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.1 (show 1 < #(s \ core) by have := le_card_sdiff core s; omega)
    rw [Finset.mem_sdiff, mem_core] at hu hv
    exact (clique hu.1 hv.1 ne).2.elim hu.2 hv.2
  obtain ⟨Q, few, same⟩ := exists_pairs_read (detects n G)
  have looks (a b : Fin n) (ha : k ≤ a) (lt : a.val < b) : (a.val, b.val) ∈ Q ∨ (b.val, a.val) ∈ Q := by
    by_contra unread
    let G' : SimpleGraph (Fin n) := .fromRel fun u v => u < k ∨ u = a ∧ v = b
    have some : ¬G'.CliqueFree (k + 2) := by
      refine fun free => free (insert a (insert b core)) ⟨fun u hu v hv ne => ⟨ne, ?_⟩, ?_⟩
      · simp only [mem_coe, mem_insert, mem_core] at hu hv
        grind
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_core] <;> simp only [mem_insert, mem_core] <;> omega
    simpa [some, none] using same G' _ (detects n G') fun u v mem => by simp only [G, G', SimpleGraph.fromRel_adj]; grind
  obtain ⟨m, fits, most⟩ : ∃ m, k + m + m ≤ n ∧ n ≤ 3 * m := ⟨(n - k) / 2, by omega⟩
  have pairs : Ico k (k + m) ×ˢ Ico (k + m) (k + m + m) ⊆ Q.image fun p => (min p.1 p.2, max p.1 p.2) := fun ⟨a, b⟩ mem => by
    simp only [mem_product, mem_Ico] at mem
    obtain h | h := looks ⟨a, by omega⟩ ⟨b, by omega⟩ mem.1.1 (mem.1.2.trans_le mem.2.1) <;>
      exact mem_image.2 ⟨_, h, by simp; omega⟩
  have : m * m ≤ T n := by simpa using (card_le_card pairs).trans (card_image_le.trans few)
  rw [Real.rpow_two, ← Nat.cast_pow, Nat.cast_le]
  exact (Nat.pow_le_pow_left most 2).trans (by linarith)

end CliqueCounting
