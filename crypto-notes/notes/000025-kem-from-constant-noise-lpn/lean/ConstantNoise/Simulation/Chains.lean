import ConstantNoise.Simulation.Reprogramming

/-! # Changing one block of a chain

The inputs along the chains are distinct. So a block may be drawn again without disturbing the other chains or the
earlier blocks of its own. -/

noncomputable section
namespace ConstantNoise
variable {H H' : Hash} {S : Use → Prop} {ch ch' : Chain} {j j' : ℕ} {μ : Law Hash} {B : ℕ}

theorem chainLength_le (i : Fin 9) : chainLength i ≤ 2 ^ 21 := by unfold chainLength; split <;> omega

theorem le_chainLength (i : Fin 9) : 128 ≤ chainLength i := by unfold chainLength; split <;> omega

theorem castSucc_ne_eight (i : Fin 8) : i.castSucc ≠ 8 := Fin.castSucc_ne_last i

theorem chainLength_slow (i : Fin 8) : chainLength i.castSucc = 2 ^ 21 := by
  unfold chainLength; exact ite_eq_right (castSucc_ne_eight i)

/-- The number of the last step of a chain, if the steps are counted from 0. -/
def lastStep (i : Fin 9) : ℕ := chainLength i - 1

theorem lastStep_succ (i : Fin 9) : lastStep i + 1 = chainLength i := by
  have := le_chainLength i
  unfold lastStep; omega

theorem lastStep_lt (i : Fin 9) : lastStep i < chainLength i := by have := lastStep_succ i; omega

theorem Chain.num_input (lt : j < chainLength ch.2) (last : Str 1088) :
    num (ch.input j last).2.1 = 2 ^ 32 * ch.2 + (j + 1) := by
  have := chainLength_le ch.2
  exact Complexity.num_bin (by omega)

theorem Chain.chain_input (lt : j < chainLength ch.2) (last : Str 1088) : (ch.input j last).chain = ch := by
  have := chainLength_le ch.2
  have number : (2 ^ 32 * ch.2.val + (j + 1)) / 2 ^ 32 = ch.2.val := by
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have string : (ch.input j last).1 = ch.1 := by cases ch; rfl
  rw [ChainInput.chain, Chain.num_input lt, number, Fin.ofNat_val_eq_self, string]

theorem Chain.input_inj {last last' : Str 1088} (lt : j < chainLength ch.2) (lt' : j' < chainLength ch'.2)
    (e : ch.input j last = ch'.input j' last') : ch = ch' ∧ j = j' := by
  obtain rfl : ch = ch' := by rw [← Chain.chain_input lt last, e, Chain.chain_input lt']
  have := Chain.num_input lt last
  rw [e, Chain.num_input lt'] at this
  exact ⟨rfl, by omega⟩

theorem chainEnd_eq (H : Hash) (ξ : Str 704) (i : Fin 9) :
    chainEnd H ξ i = H.get (.chain (H.stepInput (ξ, i) (lastStep i))) := by
  rw [chainEnd, ← lastStep_succ, ← chainBlock_succ]

theorem tag_eq (H : Hash) (ξ : Str 704) : tag H ξ = H.get (.chain (H.stepInput (ξ, 8) (lastStep 8))) := by
  rw [tag, chainEnd_eq, reread_ofBits (by simp)]

theorem Hash.DiffersOnly.chainEnd (h : H'.DiffersOnly H S) {ξ : Str 704} {i : Fin 9}
    (no : ∀ x, S (.chain x) → x.chain ≠ (ξ, i)) : chainEnd H' ξ i = chainEnd H ξ i :=
  h.chainBlock (ξ, i) fun _ lt mem => no _ mem (Chain.chain_input lt _)

/-! ## Hash queries -/

theorem chainInput_hash (x : ChainInput) (j : ℕ) :
    (Query.hash .shake256 (toBits x) j).chainInput = if j ≤ 1 then some x else none := by
  have length : (toBits x).length = 1024 := by simp [length_toBits]
  have back : ofBits ((toBits x).getD · 0) = x := ofBits_tape x
  simp only [Query.chainInput, length, back, true_and]

theorem of_chainInput {q : Query} {x : ChainInput} (h : q.chainInput = some x) :
    ∃ j ≤ 1, q = .hash .shake256 (toBits x) j := by
  cases q with
  | hash f y j =>
    rw [Query.chainInput] at h
    split_ifs at h with form
    obtain ⟨rfl, length, le⟩ := form
    refine ⟨j, le, congrArg (Query.hash _ · j) (List.ext_getElem (by simp [length, length_toBits]) fun i hi hi' => ?_)⟩
    have := (ofBits_eq_iff _ _).1 (Option.some.inj h) i (by rwa [← length_toBits x])
    simpa only [tape, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hi, hi', Option.getD_some] using this
  | _ => cases h

/-- A hash query notices a change to a chain only if it asks for the first block at the changed input. -/
theorem Hash.DiffersOnly.block (h : H'.DiffersOnly H S) {f : Shake} {x : List F2}
    (other : ∀ u, S u → f = u.shake → x = u.input → ∃ y, u = .chain y)
    (chain : ∀ y, (Query.hash f x j).chainInput = some y → ¬ S (.chain y)) :
    f.block (H' f x) (j - 1) = f.block (H f x) (j - 1) := by
  by_cases hit : ∃ u, S u ∧ f = u.shake ∧ x = u.input
  · obtain ⟨u, mem, rfl, rfl⟩ := hit
    obtain ⟨y, rfl⟩ := other u mem rfl rfl
    have late : ¬ j ≤ 1 := fun le => chain y ((chainInput_hash y j).trans (ite_eq_left le)) mem
    refine congrArg tape (funext fun i => h.later y _ ?_)
    show 1088 ≤ (j - 1) * 1088 + _
    omega
  · rw [h.elsewhere f x fun u mem e => hit ⟨u, mem, e⟩]

/-! ## Drawing a block again -/

/-- Let step `j` of the chain give the block `v`. -/
def Hash.withBlock (H : Hash) (ch : Chain) (j : ℕ) (v : Str 1088) : Hash := H.set (.chain (H.stepInput ch j)) v

variable (H) (v : Str 1088)

theorem withBlock_differs (ch : Chain) (j : ℕ) : (H.withBlock ch j v).DiffersOnly H (· = .chain (H.stepInput ch j)) :=
  H.set_differs v rfl (by simp)

theorem chainBlock_set (lt : j < chainLength ch.2) (last : Str 1088) (le : j' ≤ chainLength ch'.2) (other : ch' = ch → j' ≤ j) :
    chainBlock (H.set (.chain (ch.input j last)) v) ch'.1 ch'.2 j' = chainBlock H ch'.1 ch'.2 j' :=
  (H.set_differs (S := (· = .chain (ch.input j last))) v rfl (by simp)).chainBlock ch' fun i hi e => by
    obtain ⟨same, rfl⟩ := Chain.input_inj (hi.trans_le le) lt (Use.chain.inj e)
    exact absurd (other same) (by omega)

theorem stepInput_withBlock (lt : j < chainLength ch.2) (le : j' ≤ chainLength ch'.2) (other : ch' = ch → j' ≤ j) :
    (H.withBlock ch j v).stepInput ch' j' = H.stepInput ch' j' :=
  congrArg (ch'.input j') (chainBlock_set H v lt _ le other)

theorem chainBlock_withBlock (lt : j < chainLength ch.2) : chainBlock (H.withBlock ch j v) ch.1 ch.2 (j + 1) = v := by
  rw [chainBlock_succ, stepInput_withBlock H v lt lt.le fun _ => le_rfl]
  exact H.get_set _ v

/-- **Each block of a chain is uniform**, given the rest of the oracle. -/
theorem IsRandom.withBlock (random : IsRandom μ B) (lt : j < chainLength ch.2) : Keeps μ fun v H => H.withBlock ch j v :=
  Keeps.adaptive (T := fun last (v : Str 1088) (H : Hash) => H.set (.chain (ch.input j last)) v)
    (fun _ => random.set (random.fits (by simp)) _) (fun H => chainBlock H ch.1 ch.2 j)
    fun last v H => chainBlock_set H v lt last lt.le fun _ => le_rfl

theorem chainEnd_withBlock (ξ ξ' : Str 704) (i i' : Fin 9) :
    chainEnd (H.withBlock (ξ, i) (lastStep i) v) ξ' i' = if ξ' = ξ ∧ i' = i then v else chainEnd H ξ' i' := by
  split_ifs with same
  · rw [same.1, same.2, chainEnd, ← lastStep_succ]
    exact chainBlock_withBlock (ch := (ξ, i)) H v (lastStep_lt i)
  · exact chainBlock_set (ch := (ξ, i)) (ch' := (ξ', i')) H v (lastStep_lt i) _ le_rfl fun e => absurd (Prod.mk.inj e) same

theorem law_tag_withBlock (ξ : Str 704) : (law fun v => tag (H.withBlock (ξ, 8) (lastStep 8) v) ξ) = unif _ := by
  simp only [tag, chainEnd_withBlock, and_self, ite_true]
  exact law_reread (by simp)

/-- One uniform summand makes Slow uniform. -/
theorem law_slow_withBlock (ξ : Str 704) (i : Fin 8) :
    (law fun v => slowParts (H.withBlock (ξ, i.castSucc) (lastStep i.castSucc) v) ξ) = unif _ := by
  have shift (v) : slow (H.withBlock (ξ, i.castSucc) (lastStep i.castSucc) v) ξ =
      v + ∑ i' ∈ Finset.univ.erase i, chainEnd H ξ i'.castSucc := by
    rw [slow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), chainEnd_withBlock, ite_eq_left ⟨rfl, rfl⟩]
    refine congrArg _ (Finset.sum_congr rfl fun i' mem => ?_)
    rw [chainEnd_withBlock, ite_eq_right fun e => Finset.ne_of_mem_erase mem (Fin.castSucc_inj.1 e.2)]
  simp only [slowParts, shift]
  rw [law_comp (law_add_right _) (reread : Str 1088 → SlowParts), law_reread (by simp)]

end ConstantNoise
