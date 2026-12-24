import Vrf.Vole.AesHide.Proof.Meet
/-! # With no right guess, no call meets a hidden argument, a hidden answer at an inner node, or the point of the coins -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
variable {P : Params} {σ : Type} {ν : ℕ}

theorem orth_inj (b : F2) : Injective fun s : Blk => orth s + b • s := fun s s' h => by
  have lo (i : ℕ) (hi : i < 64) := congrFun h ⟨i, by omega⟩
  have up (i : ℕ) (hi : i < 64) := congrFun h ⟨i + 64, by omega⟩
  simp only [orth, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel] at lo up
  have both (i : ℕ) (hi : i < 64) : s ⟨i, by omega⟩ = s' ⟨i, by omega⟩ ∧ s ⟨i + 64, by omega⟩ = s' ⟨i + 64, by omega⟩ := by
    have a := lo i hi; have c := up i hi
    rw [dif_pos hi, dif_pos hi] at a
    rw [dif_neg (by omega), dif_neg (by omega)] at c
    exact (by decide : ∀ b x x' y y' : F2, x + y + b * x = x' + y' + b * x' → x + b * y = x' + b * y' → x = x' ∧ y = y') _ _ _ _ _ a c
  funext ⟨i, hi⟩
  by_cases c : i < 64
  · exact (both i c).1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 64 := ⟨i - 64, by omega⟩
    exact (both j (by omega)).2
attribute [local irreducible] List.finRange
theorem count_key {ι : Type} [Fintype ι] {f : ι → Blk} (h : Injective f) (k : Blk) (c : ℕ) :
    ∑ j, (if f j = k then c else 0) = if ∃ j, f j = k then c else 0 := by
  split
  · next e => obtain ⟨j, rfl⟩ := e; simp [h.eq_iff]
  · next e => exact sum_eq_zero fun j _ => if_neg fun a => e ⟨j, a⟩
/-- The guesses that an entry of AES-128 stands for, in one proof. -/
def Made.guesses (m : Made P) (k x y : Blk) : List Blk := (faker P).guess m.σ m.π m.note ⟨.inr (.inl (k, true, x)), y⟩
theorem guess_lo (m : Made P) {e : Σ z, V P z} {k x y} (h : cell e = .lo k x y) :
    (faker P).guess m.σ m.π m.note e = m.guesses k x y := by
  rcases e with ⟨z | ⟨k', f, x'⟩ | ⟨k', f, x'⟩, v⟩
  · cases h
  · cases f <;> cases h <;> rfl
  · cases f <;> cases h
theorem length_guesses {m : Made P} (inj : Injective m.key) (k x y) :
    (m.guesses k x y).length ≤ if ∃ j, m.key j = k then 2 else 0 := by
  rw [← count_key inj, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Made.guesses, faker, List.length_append, List.length_flatMap, sum_map_toList, Made.key, add_assoc]
  refine add_le_add (sum_le_sum fun p _ => ?_) (add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun p _ => ?_)) <;> split <;> simp [*]
theorem cancel₃ (a b c : Blk) : a + b + c + c + b = a := by
  rw [add_assoc (a + b), blk_add_self, add_zero, add_assoc, blk_add_self, add_zero]
theorem arg_mem {m : Made P} (v : m.Valid) (j y) : m.δ ∈ m.guesses (m.key j) (m.arg j) y := by
  simp only [Made.guesses, faker, List.mem_append, List.mem_flatMap, mem_toList, mem_univ, true_and, if_true, v.chal, v.lab]
  rcases j with p | p | e
  · exact .inl (.inl ⟨p, by rw [if_pos (by rfl)]; exact List.mem_cons.2 (.inl (cancel₃ ..).symm)⟩)
  · exact .inl (.inr ⟨p, by rw [if_pos (by rfl)]; exact List.mem_singleton.2 (cancel₃ ..).symm⟩)
  · refine .inr ⟨e, ?_⟩
    rw [if_pos (by rfl), List.mem_singleton]
    show m.δ = m.v.lab e.1 + m.δ + m.v.lab e.1
    rw [add_right_comm, blk_add_self, zero_add]
theorem node_mem {m : Made P} (v : m.Valid) (p x) : m.δ ∈ m.guesses (m.key (.inl p)) x (m.node p) := by
  simp only [Made.guesses, faker, List.mem_append, List.mem_flatMap, mem_toList, mem_univ, true_and, if_true, v.chal]
  refine .inl (.inl ⟨p, ?_⟩)
  rw [if_pos (by rfl)]
  refine List.mem_cons_of_mem _ (List.mem_singleton.2 ?_)
  have e : m.node p + m.o ⟨p.1, p.2.succ⟩ =
      orth (m.seed p.1 (p.2 + 1)) + (part m.c p.1 p.2.succ + 1) • m.seed p.1 (p.2 + 1) := by
    show m.o _ + _ • m.seed p.1 (p.2 + 1) + _ + _ = _
    rw [add_right_comm, add_right_comm (m.o _), blk_add_self, zero_add, add_comm]
  show m.δ = invFun _ (m.node p + m.o ⟨p.1, p.2.succ⟩) + above P.G m.o p.1 (p.2 + 1)
  rw [e, leftInverse_invFun (orth_inj _), Made.seed, add_assoc, blk_add_self, add_zero]

/-- All guesses of an entry, before the list is cut. -/
theorem guess_eq (u : State P σ) (t : ℕ) (e : Σ z, V P z) : (system P t).guess (u.sim t) e =
    (u.made.flatMap fun y => y.2.elim [] fun m => ((faker P).guess m.σ m.π m.note e).map (y.1, ·)).take t := by
  simp only [system, Ops.system, State.sim, List.flatMap_map, Outer.fixed, List.filterMap_some]
  congr 2; funext y
  cases y.2 <;> rfl
theorem length_all (l : List (P.St × Option (Made P))) (f : Made P → List Blk) (a : Made P → Prop) [DecidablePred a] (c : ℕ)
    (h : ∀ m ∈ l.filterMap (·.2), (f m).length ≤ if a m then c else 0) :
    (l.flatMap fun y => y.2.elim [] fun m => (f m).map (y.1, ·)).length ≤ c * (l.filterMap (·.2)).countP (a ·) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨s, _ | m⟩ := y
    · simpa using ih (by simpa using h)
    · simp only [List.filterMap_cons, List.forall_mem_cons] at h
      have := ih h.2; have := h.1
      simp only [List.flatMap_cons, Option.elim_some, List.length_append, List.length_map, List.filterMap_cons, List.countP_cons, mul_add]
      by_cases b : a m <;> (simp_all; try omega)
theorem guessed_of {u : State P σ} {D} (G : Good u D) {t} {e} (he : e ∈ u.asked) {m} (hm : m ∈ u.ms)
    (h : m.δ ∈ (faker P).guess m.σ m.π m.note e)
    (len : (u.made.flatMap fun y => y.2.elim [] fun m => ((faker P).guess m.σ m.π m.note e).map (y.1, ·)).length ≤ t) :
    u.Guessed t := by
  obtain ⟨⟨s, y⟩, hy, rfl : y = some m⟩ := List.mem_filterMap.1 hm
  refine ⟨(m.s, m.w), (G.valid m hm).2, List.mem_flatMap.2 ⟨e, he, ?_⟩⟩
  rw [guess_eq, List.take_of_length_le len]
  exact List.mem_flatMap.2 ⟨_, hy, List.mem_map.2 ⟨m.δ, h, by rw [G.named s m hy]; rfl⟩⟩
theorem miss_lo {u : State P σ} {D} (G : Good u D) (few : ¬ Crowded ν u.ms) (ng : ¬ u.Guessed (2 * ν)) {m} (hm : m ∈ u.ms)
    {e} (he : e ∈ D) {k x y} (h : cell e = .lo k x y) : (∀ j, m.key j = k → m.arg j ≠ x) ∧ ∀ p, m.key (.inl p) = k → m.node p ≠ y := by
  have a : e ∈ u.asked := G.asked e he (.inl (by
    rcases e with ⟨z | z | ⟨k', f, x'⟩, v⟩
    · cases h
    · exact ⟨z, rfl⟩
    · cases f <;> cases h))
  have no : m.δ ∉ m.guesses k x y := fun c => ng (guessed_of G a hm (guess_lo m h ▸ c) (by
    simp only [guess_lo _ h]
    exact (length_all _ _ (fun m => ∃ j, m.key j = k) 2 fun m hm => length_guesses (G.valid m hm).1.keys ..).trans
      (Nat.mul_le_mul_left _ (not_lt.1 fun c => few ⟨k, c⟩))))
  exact ⟨fun j a b => no (a ▸ b ▸ arg_mem (G.valid m hm).1 j y), fun p a b => no (a ▸ b ▸ node_mem (G.valid m hm).1 p x)⟩
theorem miss_coins {u : State P σ} {D} (G : Good u D) (pos : 0 < ν) (ng : ¬ u.Guessed (2 * ν)) {m} (hm : m ∈ u.ms)
    {e} (he : e ∈ D) : e.1 ≠ .inl (.coins m.σ m.δ) := fun h => by
  have a := G.asked e he (.inr ⟨_, _, h⟩)
  obtain ⟨z, v⟩ := e
  obtain rfl : z = _ := h
  refine ng (guessed_of G a hm (by simp [faker]) ((length_all _ _ (fun m' => m.σ = m'.σ) 1 fun m' _ => ?_).trans ?_))
  · simp only [faker]; split <;> simp
  · have : u.ms.countP (fun m' => m.σ = m'.σ) ≤ 1 := by
      have nd : (u.ms.map (·.σ)).Nodup := List.pairwise_map.2 (G.beside.imp fun b => b.2.1)
      refine le_trans (le_of_eq ?_) (List.nodup_iff_count_le_one.1 nd m.σ)
      rw [List.count, List.countP_map]
      exact List.countP_congr fun x _ => by rw [Function.comp_apply, decide_eq_true_eq, beq_iff_eq, eq_comm]
    exact (Nat.mul_le_mul_left _ this).trans (by omega)
end Vrf.Vole.Cipher
