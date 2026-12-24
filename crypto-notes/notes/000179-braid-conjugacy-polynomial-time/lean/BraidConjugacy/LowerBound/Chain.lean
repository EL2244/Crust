import BraidConjugacy.LowerBound.Linking
import BraidConjugacy.LowerBound.Norm
import BraidConjugacy.LowerBound.Penner

/-!
# A chain of doubled cycles

The first braid of the example (Section 20 of the paper) rotates consecutive blocks of `p 0, p 1, …` strands, links each
block with the next one, and has every strand doubled. Its crossings alternate in sign.
-/

noncomputable section

namespace BraidConjugacy

variable {w : List ℕ} {p : ℕ → ℕ} {i k lo hi r s x y : ℕ} {β β' γ γ' : Braid}

theorem onStrands_altWord (h : ∀ i ∈ w, lo ≤ i ∧ i + 1 < hi) : OnStrands lo hi (altWord w) := List.forall_mem_map.2 h

/-- The sign of the crossing `alt i`. -/
def altSign (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

theorem natAbs_altSign (i : ℕ) : (altSign i).natAbs = 1 := by unfold altSign; split <;> rfl

@[simp] theorem perm_alt : perm (alt i) = Equiv.swap i (i + 1) := by unfold alt; split <;> simp

theorem link_alt : link (alt i) x y = if x = i ∧ y = i + 1 ∨ y = i ∧ x = i + 1 then altSign i else 0 := by
  have undone := link_mul (σ i) (σ i)⁻¹ x y
  simp only [mul_inv_cancel, link_one, link_σ, map_inv, perm_σ, Equiv.swap_inv, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at undone
  unfold alt altSign
  split
  · exact link_σ
  · split_ifs at undone ⊢ <;> omega

/-! ## The chain -/

theorem perm_range' (lo k x : ℕ) : perm (altBraid (List.range' lo k)) x =
    if lo ≤ x ∧ x < lo + k then x + 1 else if x = lo + k then lo else x := by
  induction k generalizing lo with
  | zero => simp only [List.range'_zero, altBraid_nil, map_one, Equiv.Perm.one_apply]; grind
  | succ k ih =>
    rw [List.range'_succ, altBraid_cons, map_mul, Equiv.Perm.mul_apply, ih, perm_alt, Equiv.swap_apply_def]
    clear ih; grind

/-- The full twist of the two strands next to the cut `c`. -/
def clasp (c : ℕ) : List ℕ := if c = 0 then [] else [c - 1, c - 1]

theorem perm_clasp (c : ℕ) : perm (altBraid (clasp c)) = 1 := by
  unfold clasp; split <;> simp [altBraid_cons]

theorem link_clasp (c : ℕ) (h : x < y) :
    link (altBraid (clasp c)) x y = if y = x + 1 ∧ y = c then 2 * altSign (c - 1) else 0 := by
  unfold clasp
  split <;> simp only [altBraid_cons, altBraid_nil, mul_one, link_one, link_mul, link_alt, perm_alt,
    Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right] <;> split_ifs <;> omega

/-- The chain of the first `s` cycles. -/
def chain (p : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | s + 1 => List.range' (offset p s) (p s - 1) ++ (chain p s ++ clasp (offset p s))

theorem rotation_mem (lo k : ℕ) : altBraid (List.range' lo k) ∈ Br lo (lo + k + 1) :=
  (onStrands_altWord fun i h => by rw [List.mem_range'_1] at h; omega).mem

theorem mem_chain (h : i + 1 < p 0) (hs : 0 < s) : i ∈ chain p s := by
  induction s, hs using Nat.le_induction with
  | base => exact List.mem_append_left _ (List.mem_range'_1.2 ⟨i.zero_le, show i < 0 + (p 0 - 1) by omega⟩)
  | succ s _ ih => exact List.mem_append_right _ (List.mem_append_left _ ih)

section
variable (pos : ∀ k, 0 < p k)
include pos

theorem lt_of_mem_chain (h : i ∈ chain p s) : i + 1 < offset p s := by
  induction s with
  | zero => cases h
  | succ s ih =>
    have := pos s
    simp only [chain, List.mem_append, List.mem_range'_1] at h
    rw [offset_succ]
    rcases h with h | h | h
    · omega
    · have := ih h; omega
    · unfold clasp at h; split at h <;> simp at h; omega

theorem length_chain_le (s : ℕ) : (chain p s).length ≤ 2 * offset p s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have := pos s
    have : (clasp (offset p s)).length ≤ 2 := by unfold clasp; split <;> simp
    simp only [chain, List.length_append, List.length_range', offset_succ]
    omega

theorem chain_mem (s : ℕ) : altBraid (chain p s) ∈ Br 0 (offset p s) :=
  (onStrands_altWord fun i h => ⟨i.zero_le, lt_of_mem_chain pos h⟩).mem

/-- The chain moves each strand one step along its cycle. -/
theorem perm_chain (hk : k < s) (hr : r < p k) :
    perm (altBraid (chain p s)) (offset p k + r) = offset p k + (r + 1) % p k := by
  induction s with
  | zero => omega
  | succ s ih =>
    simp only [chain, altBraid_append, map_mul, perm_clasp, mul_one, Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt | rfl
    · have := offset_succ.ge.trans (offset_mono (width := p) lt)
      have := Nat.mod_lt (r + 1) (pos k)
      rw [ih lt, perm_of_outside (rotation_mem _ _) (.inl (by omega))]
    · rw [perm_of_outside (chain_mem pos k) (.inr (Nat.le_add_right ..)), perm_range']
      by_cases last : r + 1 = p k
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), last, Nat.mod_self, add_zero]
      · rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega), add_assoc]

/-- Strands of different blocks cross only in the clasps. -/
theorem link_chain (hx : x < offset p k) (hy : offset p k ≤ y) (lt : y < offset p s) :
    link (altBraid (chain p s)) x y = if y = x + 1 then 2 * altSign (offset p k - 1) else 0 := by
  induction s with
  | zero => simp [offset] at lt
  | succ s ih =>
    have le : offset p k ≤ offset p s := offset_mono (Nat.le_of_not_lt fun h => ((offset_mono h).trans hy).not_gt lt)
    rw [chain, altBraid_append, altBraid_append, link_mul, link_mul, map_mul, perm_clasp, mul_one,
      link_of_outside (rotation_mem _ _) (.inl (perm_mem_interval (chain_mem pos s) x.zero_le (by omega)).2),
      link_clasp _ (by omega), Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    rcases lt_or_ge y (offset p s) with h | h
    · rw [ih h]; split_ifs <;> omega
    · have := @congrArg _ _ (offset p s - 1) (offset p k - 1) altSign
      rw [link_comm, link_of_outside (chain_mem pos s) (.inr h)]; split_ifs <;> omega

end

/-! ## Doubling -/

/-- The strand `i` becomes the pair of strands `2 i` and `2 i + 1`. -/
def doubled (w : Word) : Word := cableWord (fun _ => 2) w

/-- The crossing of two pairs. -/
def crossPairs (i : ℕ) : Braid := σ (2 * i + 1) * (σ (2 * i) * (σ (2 * i + 2) * σ (2 * i + 1)))

theorem offset_two (i : ℕ) : offset (fun _ => 2) i = 2 * i := by simp [offset, mul_comm]

theorem doubled_cons (l : ℕ × Bool) (w : Word) : doubled (l :: w) =
    cond l.2 (crossWord (2 * l.1) 2 2) (FreeGroup.invRev (crossWord (2 * l.1) 2 2)) ++ doubled w := by
  rw [← offset_two]; rfl

theorem length_doubled (w : Word) : (doubled w).length = 4 * w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [doubled_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, add_comm]
    cases l.2 <;> rfl

theorem OnStrands.doubled {w : Word} (h : OnStrands 0 hi w) : OnStrands 0 (2 * hi) (doubled w) :=
  offset_two hi ▸ h.cableWord _

/-- The pairs of strands of `γ` are permuted and linked as the strands of `β` are, and a twist of a pair slides along
the pair. -/
structure Doubles (β γ : Braid) : Prop where
  perm_eq (x : ℕ) : perm γ x = 2 * perm β (x / 2) + x % 2
  link_eq {x y : ℕ} : x / 2 ≠ y / 2 → link γ x y = link β (x / 2) (y / 2)
  slide (j : ℕ) : γ * σ (2 * j) = σ (2 * perm β j) * γ

theorem Doubles.mul (h : Doubles β γ) (h' : Doubles β' γ') : Doubles (β * β') (γ * γ') := by
  have half (x : ℕ) : perm γ' x / 2 = perm β' (x / 2) ∧ perm γ' x % 2 = x % 2 := by rw [h'.perm_eq]; omega
  refine ⟨fun x => ?_, fun {x y} ne => ?_, fun j => ?_⟩
  · simp only [map_mul, Equiv.Perm.mul_apply, h.perm_eq, half]
  · rw [link_mul, link_mul, h'.link_eq ne, h.link_eq (by simpa only [half] using (perm β').injective.ne ne)]
    simp only [half]
  · rw [map_mul]
    exact SemiconjBy.mul_left (h.slide _) (h'.slide j)

theorem Doubles.inv (h : Doubles β γ) : Doubles β⁻¹ γ⁻¹ := by
  have half (x : ℕ) : perm γ⁻¹ x / 2 = perm β⁻¹ (x / 2) ∧ perm γ⁻¹ x % 2 = x % 2 := by
    have e : x = _ := Eq.trans (by simp) (h.perm_eq (perm γ⁻¹ x))
    exact ⟨by rw [show x / 2 = perm β (perm γ⁻¹ x / 2) by omega]; simp, by omega⟩
  refine ⟨fun x => by have := half x; omega, fun {x y} ne => ?_, fun j => ?_⟩
  · have h₁ := link_mul γ γ⁻¹ x y
    have h₂ := link_mul β β⁻¹ (x / 2) (y / 2)
    rw [h.link_eq (by simpa only [half] using (perm β⁻¹).injective.ne ne)] at h₁
    simp only [half, mul_inv_cancel, link_one] at h₁ h₂
    omega
  · exact SemiconjBy.inv_symm_left (by simpa [SemiconjBy] using h.slide (perm β⁻¹ j))

theorem link_crossPairs (h : x / 2 ≠ y / 2) : link (crossPairs i) x y = link (σ i) (x / 2) (y / 2) := by
  have mem : crossPairs i ∈ Br (2 * i) (2 * i + 4) := by
    refine mul_mem ?_ (mul_mem ?_ (mul_mem ?_ ?_)) <;> exact σ_mem_Br (by omega) (by omega)
  rw [link_σ]
  by_cases hx : x < 2 * i ∨ 2 * i + 4 ≤ x
  · rw [link_of_outside mem hx, ite_eq_right (by omega)]
  obtain rfl | rfl | rfl | rfl : x = 2 * i ∨ x = 2 * i + 1 ∨ x = 2 * i + 2 ∨ x = 2 * i + 3 := by omega
  all_goals
    simp only [crossPairs, link_mul, link_σ, map_mul, Equiv.Perm.mul_apply, perm_σ, Equiv.swap_apply_eq_iff]
    simp +arith only [Equiv.swap_apply_def, ite_true, ite_false, false_and, and_false, false_or, or_false]
    grind

theorem doubles_crossPairs (i : ℕ) : Doubles (σ i) (crossPairs i) := by
  refine ⟨fun x => ?_, link_crossPairs, fun j => ?_⟩
  · simp only [crossPairs, map_mul, Equiv.Perm.mul_apply, perm_σ, Equiv.swap_apply_def]
    grind (splits := 30)
  have far {a b : ℕ} (h : a + 2 ≤ b ∨ b + 2 ≤ a) : Commute (σ a) (σ b) :=
    commute_of_disjoint (σ_mem_Br le_rfl (Nat.lt_succ_self _)) (σ_mem_Br le_rfl (Nat.lt_succ_self _)) (by omega)
  have slide {a b c : Braid} (ab : a * b * a = b * a * b) (bc : b * c * b = c * b * c) (ac : Commute a c) :
      b * (a * (c * b)) * a = c * (b * (a * (c * b))) :=
    calc _ = b * c * (a * b * a) := by simp only [mul_assoc, ac.left_comm]
      _ = b * c * b * (a * b) := by rw [ab]; simp only [mul_assoc]
      _ = _ := by rw [bc]; simp only [mul_assoc, ac.left_comm]
  rw [perm_σ, Equiv.swap_apply_def]
  split_ifs with h h'
  · exact h ▸ slide (σ_braid _) (σ_braid _) (far (.inl le_rfl))
  · rw [h', crossPairs, (far (.inl le_rfl)).left_comm]
    exact slide (σ_braid (2 * i + 1)).symm (σ_braid (2 * i)).symm (far (.inr le_rfl))
  · exact (far (by omega)).mul_left ((far (by omega)).mul_left ((far (by omega)).mul_left (far (by omega))))

theorem doubles_doubled (w : Word) : Doubles (braid w) (braid (doubled w)) := by
  have cross (i : ℕ) : braid (crossWord (2 * i) 2 2) = crossPairs i :=
    show braid [(2 * i + 1, true), (2 * i, true), (2 * i + 2, true), (2 * i + 1, true)] = _ by
      simp [braid_cons, crossPairs]
  induction w with
  | nil => constructor <;> simp [doubled, cableWord, Nat.div_add_mod]
  | cons l w ih =>
    rw [doubled_cons, braid_cons, braid_append]
    refine .mul ?_ ih
    cases l.2
    exacts [by simpa [cross] using (doubles_crossPairs l.1).inv, by simpa [cross] using doubles_crossPairs l.1]

/-- The double of an alternating braid stretches the loop around the first two pairs. -/
theorem two_pow_le_norm_of_doubled {c z : F} (h₀ : 0 ∈ w) (h₁ : 1 ∈ w)
    (e : braid (doubled (altWord w)) ^ k • around 0 4 = c * z * c⁻¹) : 2 ^ k ≤ 2 * z.norm := by
  -- Pull out the second peg of each pair.
  let thin : F →* F := FreeGroup.lift fun i => if i % 2 = 0 then .of (i / 2) else 1
  have short : (thin z).norm ≤ 1 * z.norm := norm_map_le thin (fun i => by
    rw [FreeGroup.lift_apply_of]; split; exacts [(FreeGroup.norm_of _).le, Nat.zero_le 1]) z
  have undoes (x : F) : thin (thicken (fun _ => 2) x) = x :=
    eq_on_F (fun x => thin (thicken (fun _ => 2) x)) id x fun i => by
      simp only [thicken_of, offset_two, id]
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 from rfl, around_succ (Nat.le_succ _), around_succ_self]
      simp [thin]
  have cabled (k : ℕ) (x : F) :
      braid (doubled (altWord w)) ^ k • thicken (fun _ => 2) x = thicken (fun _ => 2) (altBraid w ^ k • x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, ih]; exact cableWord_smul_thicken _ _ _
  rw [show around 0 4 = thicken (fun _ => 2) (around 0 2) by
    rw [thicken_around (Nat.zero_le 2), offset_two, offset_two], cabled] at e
  have e := congrArg thin e
  rw [undoes, map_mul, map_mul, map_inv] at e
  exact (two_pow_le_norm h₀ h₁ e).trans (by omega)

end BraidConjugacy
