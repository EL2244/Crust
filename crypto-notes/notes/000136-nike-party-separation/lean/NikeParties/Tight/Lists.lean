import NikeParties.Tight.Groups
import NikeParties.Tight.Code

/-!
# The protocol of Proposition 8.1, with ideal keys

The parties sit in a ring, and every `k` consecutive ones form a group. The keys of the groups, each cut down to an
element of the field, make up a word `w`. A party knows `k` coordinates of `w`, and lists the codewords that have them.
-/

noncomputable section

namespace NikeParties.Tight

open Complexity Function

variable {F : Type} [Field F] [Fintype F] [Coded F] {k d r n : ℕ} [NeZero k]

/-- The group `j` consists of the parties `j, j + 1, …, j + k - 1`, so party `i` plays the role `t` in the group
`i - t`. -/
def ring (t : Fin k) : Equiv.Perm (Fin (k + d)) := Equiv.subRight (t.castAdd d)

theorem ring_injective (i : Fin (k + d)) : Injective fun t => ring t i :=
  sub_right_injective.comp (Fin.castAdd_injective k d)

/-- The list of party `i`, who has the given keys. The map `symbol` cuts a key down to an element of the field. -/
def list (α : Fin (k + d) → F) (r : ℕ) (symbol : Word → F) (i : Fin (k + d)) (keys : Fin k → Word) : List Word :=
  (sorted (completions α r (fun t => ring t i) fun t => symbol (keys t))).map fun w => encode w

variable {α : Fin (k + d) → F} {symbol : Word → F}

theorem mem_list {i : Fin (k + d)} {keys : Fin k → Word} {z : Word} : z ∈ list α r symbol i keys ↔
    ∃ w, ((∀ t, w (ring t i) = symbol (keys t)) ∧ syndrome α r w = 0) ∧ encode w = z := by
  simp only [list, List.mem_map, mem_sorted, mem_completions, funext_iff (f := _ ∘ _), comp_apply]

theorem hasListSize_list (hr : r ≤ d) (hα : r ≤ 1 ∨ Injective α) (P : Protocol k Word) :
    (inGroups ring P (list α r symbol)).HasListSize (Fintype.card F ^ (d - r)) := by
  have length (i keys) : (list α r symbol i keys).length = Fintype.card F ^ (d - r) := by
    simpa [list, sorted] using card_completions hr hα (ring_injective i) _
  exact fun i _ _ =>
    ⟨List.ne_nil_of_length_pos ((pow_pos Fintype.card_pos _).trans_eq (length ..).symm), (length ..).le⟩

/-- Every coordinate is known to someone, so the lists meet exactly when the word of the keys is a codeword. -/
theorem lists_meet_iff (key : Fin (k + d) → Word) :
    (∃ z, ∀ i, z ∈ list α r symbol i fun t => key (ring t i)) ↔ syndrome α r (fun j => symbol (key j)) = 0 := by
  simp only [mem_list]
  refine ⟨fun ⟨z, h⟩ => ?_, fun h => ⟨_, fun i => ⟨_, ⟨fun _ => rfl, h⟩, rfl⟩⟩⟩
  obtain ⟨w, ⟨-, codeword⟩, rfl⟩ := h 0
  refine (congrArg _ (funext fun j => ?_)).trans codeword
  obtain ⟨w', ⟨knows, -⟩, same⟩ := h ((ring 0).symm j)
  simpa [encode_injective same] using (knows 0).symm

omit [Coded F] [NeZero k] in
/-- Uniform keys give a uniform word. -/
theorem pr_symbols (uniform : (randomWord n).map symbol = unif F) (A : (Fin (k + d) → F) → Prop) :
    (((randomWord n).iid (Fin (k + d))).pr fun key => A fun j => symbol (key j)) = (unif _).pr A := by
  rw [unif_fun, ← uniform, Law.iid, Law.iid, Law.pi_map, Law.pr_map]

/-- With ideal keys, the agreement probability is `q ^ (-r)`. -/
theorem ideal_agreement (hr : r ≤ d) (hα : r ≤ 1 ∨ Injective α) (uniform : (randomWord n).map symbol = unif F)
    (P : Protocol k Word) :
    ((idealExecution ring P n (list α r symbol)).pr fun run => ∃ z, ∀ i, z ∈ run.2 i) =
      1 / (Fintype.card F : ℝ) ^ r := by
  simp only [idealExecution, Law.pr_bind, Law.pr_map, lists_meet_iff]
  rw [pr_symbols uniform (syndrome α r · = 0), pr_codeword hr hα, Law.ex_const]

/-- To name a key on a party's list is to guess the `k` coordinates that the party knows. -/
theorem pr_mem_list_le (uniform : (randomWord n).map symbol = unif F) (i : Fin (k + d)) (z : Word) :
    (((randomWord n).iid (Fin (k + d))).pr fun key => z ∈ list α r symbol i fun t => key (ring t i)) ≤
      1 / (Fintype.card F : ℝ) ^ k := by
  let guess : Fin (k + d) → F := invFun encode z
  have known : (law fun (w : Fin (k + d) → F) t => w (ring t i)) = unif _ :=
    Cryptography.law_coordinates (ring_injective i)
  have chance := pr_eq_of_unif known fun t => guess (ring t i)
  rw [← pr_symbols uniform] at chance
  refine (Law.pr_mono _ fun key h => ?_).trans (chance.trans (by simp)).le
  obtain ⟨w, ⟨knows, -⟩, rfl⟩ := mem_list.1 h
  simp only [guess, leftInverse_invFun encode_injective w, knows]

/-- With ideal keys, no eavesdropper succeeds with probability above `q ^ (-k)`. -/
theorem ideal_success_le (uniform : (randomWord n).map symbol = unif F) (P : Protocol k Word)
    (Eve : Transcript (k + d) → Law (Fin (k + d) × Word)) :
    ((idealExecution ring P n (list α r symbol)).ex fun run => (Eve run.1).pr fun guess => guess.2 ∈ run.2 guess.1) ≤
      1 / (Fintype.card F : ℝ) ^ k := by
  simp only [idealExecution, Law.ex_bind, Law.ex_map]
  exact Law.ex_le_const _ fun τ =>
    (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun guess => pr_mem_list_le uniform guess.1 guess.2)

end NikeParties.Tight
