import SixRounds.Birthday.Tables

/-!
# Ten Feistel rounds and eight Even–Mansour rounds are networks

This is the only part of the analysis that looks inside the two constructions, or uses the group operation on words. For each
construction it gives the `Network`, and shows that this network `Describes` the cipher of `Definitions`.
-/

noncomputable section
namespace SixRounds.Birthday
open Cryptography Network

variable {n : ℕ} {K W : Type}

/-! ## Levels -/

/-- The round that comes next at a level. -/
def nextRound (d : Bool) (i : Fin (n + 2)) : Fin (n + 1) := ⟨if d then min i n else i - 1, by split_ifs <;> omega⟩

/-- The level after that round. -/
def nextLevel (d : Bool) (i : Fin (n + 2)) : Fin (n + 2) := if d then (nextRound d i).succ else (nextRound d i).castSucc

@[simp] theorem nextRound_castSucc (i : Fin (n + 1)) : nextRound true i.castSucc = i := Fin.ext (by simp [nextRound]; omega)
@[simp] theorem nextRound_succ (i : Fin (n + 1)) : nextRound false i.succ = i := rfl
@[simp] theorem nextLevel_castSucc (i : Fin (n + 1)) : nextLevel true i.castSucc = i.succ := by simp [nextLevel]
@[simp] theorem nextLevel_succ (i : Fin (n + 1)) : nextLevel false i.succ = i.castSucc := rfl

/-- A vertex that has a round ahead stands just before a round, or just after it and facing back. -/
theorem ahead_cases {X : Type} {p : Bool → Vertex (n + 1) K X → Prop} (right : ∀ (i : Fin (n + 1)) k x, p true (i.castSucc, k, x))
    (left : ∀ (i : Fin (n + 1)) k x, p false (i.succ, k, x)) (d : Bool) (σ : Vertex (n + 1) K X) (h : 0 < ahead d σ) : p d σ := by
  obtain ⟨⟨i, lt⟩, k, x⟩ := σ
  cases d
  · obtain _ | i := i
    exacts [absurd h (by simp [ahead]), left ⟨i, by omega⟩ k x]
  · exact right ⟨i, by simp [ahead] at h; omega⟩ k x

theorem iterate_eq_foldl {V X : Type} {f : V → V} (v : Fin (n + 1) → X → V) (g : X → Fin n → X)
    (h : ∀ i x, f (v i.castSucc x) = v i.succ (g x i)) (x : X) : f^[n] (v 0 x) = v (Fin.last n) (Fin.foldl n g x) := by
  induction n with
  | zero => rw [Fin.foldl_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Fin.foldl_succ_last]
    exact (congrArg f (ih (v ·.castSucc) (g · ·.castSucc) fun i => h i.castSucc)).trans (h ..)

theorem iterate_eq_foldr {V X : Type} {f : V → V} (v : Fin (n + 1) → X → V) (g : Fin n → X → X)
    (h : ∀ i x, f (v i.succ x) = v i.castSucc (g i x)) (x : X) : f^[n] (v (Fin.last n) x) = v 0 (Fin.foldr n g x) := by
  induction n generalizing x with
  | zero => rw [Fin.foldr_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Fin.foldr_succ_last]
    exact (congrArg _ (h (Fin.last n) x)).trans (ih (v ·.castSucc) (g ·.castSucc) (fun i => h i.castSucc) _)

/-- Given `P`, the value `y` of `Y` is at least as likely as any other, if a symmetry turns each other value into it. -/
theorem pr_div_le_of_symmetry {Ω : Type} [Finite Ω] [Nonempty Ω] [Finite W] {P : Ω → Prop} {Y : Ω → W} {y : W}
    (h : ∀ y', y' ≠ y → ∃ e : Ω → Ω, Function.Involutive e ∧ ∀ ω, P ω → Y ω = y' → P (e ω) ∧ Y (e ω) = y) :
    (unif Ω).pr P / Nat.card W ≤ (unif Ω).pr fun ω => P ω ∧ Y ω = y := by
  let := Fintype.ofFinite W
  have : Nonempty W := ⟨y⟩
  rw [Nat.card_eq_fintype_card, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]
  refine le_trans (Law.pr_mono _ fun ω hω => ⟨Y ω, hω, rfl⟩)
    (Law.pr_exists_le_card_mul_const (E := fun y' ω => P ω ∧ Y ω = y') _ fun y' => ?_)
  by_cases eq : y' = y
  · rw [eq]
  obtain ⟨e, inv, he⟩ := h y' eq
  exact (Law.pr_mono _ fun ω hω => he ω hω.1 hω.2).trans (pr_unif_comp (law_bijective inv.bijective) fun ω => P ω ∧ Y ω = y).le

/-- A random function gives every answer that is still possible with probability `1 / |W|`. -/
theorem Network.likely_randomOracle {r : ℕ} {Tag X : Type} [Finite Tag] [Finite W] [Nonempty W] (net : Network r K Tag W X)
    (T : List (Entry r Tag W)) (e : Entry r Tag W) (valid : net.Valid (T ++ [e])) :
    (randomOracle _ _).pr (Agrees · T) / Nat.card W ≤ (randomOracle _ _).pr (Agrees · (T ++ [e])) := by
  classical
  simp only [agrees_append, agrees_cons, agrees_nil, and_true]
  refine pr_div_le_of_symmetry fun y' ne => ⟨fun F => Function.update F e.1 (Equiv.swap e.2 y' (F e.1)), fun F => by simp,
    fun F contains eq => ⟨fun a ha => ?_, by simp [eq]⟩⟩
  refine (Function.update_of_ne (fun same => ne ?_) _ _).trans (contains a ha)
  rw [← eq, ← same, contains a ha]
  exact valid (z := a.1) (mem_both.2 (.inl (List.mem_append_left _ ha))) (mem_both.2 (.inl (by simp [same])))

variable [AddGroup W]

/-! ## Feistel -/

/-- Ten Feistel rounds. The tag of a point is its key. -/
def feistelNetwork (K W : Type) [AddGroup W] : Network 10 K K W (W × W) where
  w := 2
  sign _ := true
  flip e := e
  point d σ := (nextRound d σ.1, σ.2.1, if d then σ.2.2.2 else σ.2.2.1)
  next d σ y := (nextLevel d σ.1, σ.2.1, if d then (σ.2.2.2, σ.2.2.1 + y) else (σ.2.2.2 - y, σ.2.2.1))
  between z z' := (z'.1.castSucc, z.2.1, z.2.2, z'.2.2)
  solve d σ x := if d then [-σ.2.2.1 + x.1, -σ.2.2.2 + x.2] else [-x.2 + σ.2.2.2, -x.1 + σ.2.2.1]
  rounds := rfl
  width := .inr rfl
  card_block := by rw [Nat.card_prod, sq]
  flip_flip _ := rfl
  round_flip _ := rfl
  flip_eq _ _ := rfl
  sign_eq _ _ := rfl
  tag_point _ _ _ := rfl
  sign_injective := nofun
  sign_flip := nofun
  sign_point := nofun
  flip_injective := nofun
  eq_of_key := nofun
  round_point {d σ} := by revert d σ; apply ahead_cases <;> intro i k x <;> simp [before, ahead] <;> omega
  ahead_next {d σ} := by revert d σ; apply ahead_cases <;> intro i k x y <;> simp [ahead] <;> omega
  key_next _ _ _ := rfl
  point_next {d σ} := by revert d σ; apply ahead_cases <;> simp
  next_next {d σ} := by revert d σ; apply ahead_cases <;> simp
  between_point {σ} h _ := Prod.ext (Fin.ext (by simp [ahead, nextRound] at h ⊢; omega)) rfl
  word_next_injective {d σ} _ y y' h := by cases d <;> simpa using h
  pr_point_start k d z := by
    have : Finite W := .prod_left W
    cases d
    · exact (Law.pr_mono _ fun _ => congrArg (·.2.2)).trans ((pr_unif_fst (Ξ := W) (· = z.2.2)).trans (mass_unif' _)).le
    · exact (Law.pr_mono _ fun _ => congrArg (·.2.2)).trans ((pr_unif_snd (Ξ := W) (· = z.2.2)).trans (mass_unif' _)).le
  length_solve d _ _ := by cases d <;> rfl
  walk_solve {d σ} _ x := by cases d <;> simp [sub_eq_add_neg]
  solve_walk {d σ} _ ys h := match ys, h with | [y, y'], _ => by cases d <;> simp [sub_eq_add_neg]

/-- This network is the Feistel cipher with random round functions. -/
theorem feistelNetwork_describes [Finite K] [Finite W] : (feistelNetwork K W).Describes feistel (randomOracle _ _) where
  flip _ _ _ := rfl
  cipher F _ k d x := by
    let net := feistelNetwork K W
    cases d
    · have := iterate_eq_foldr (f := fun σ => net.next false σ (F (net.point false σ))) (fun i x => (i, k, x))
        (fun i x => (x.2 - F (i, k, x.1), x.1)) (fun i x => by simp [net, feistelNetwork]) x
      exact (congrArg (·.2.2) this).symm
    · have := iterate_eq_foldl (f := fun σ => net.next true σ (F (net.point true σ))) (fun i x => (i, k, x))
        (fun x i => (x.2, x.1 + F (i, k, x.2))) (fun i x => by simp [net, feistelNetwork]) x
      exact (congrArg (·.2.2) this).symm
  likely := likely_randomOracle _

/-! ## Even–Mansour -/

/-- The block at an inner level is the output of a permutation. At the last level the last round key has been added to it. -/
def finalKey (γ : Fin 9 → K → W) (i : Fin 9) (k : K) : W := if i = Fin.last 8 then γ i k else 0

@[simp] theorem finalKey_castSucc (γ : Fin 9 → K → W) (i : Fin 8) (k : K) : finalKey γ i.castSucc k = 0 :=
  ite_eq_right (Fin.castSucc_lt_last i).ne

/-- Eight Even–Mansour rounds, where `δ` recovers the key from an inner round key. The tag of a point is its direction. -/
def evenMansourNetwork (γ : Fin 9 → K → W) (δ : Fin 9 → W → K) (inverse : ∀ i, i ≠ 0 → i ≠ 8 → ∀ k, δ i (γ i k) = k) :
    Network 8 K Bool W W where
  w := 1
  sign d := d
  flip e := ((e.1.1, !e.1.2.1, e.2), e.1.2.2)
  point d σ := (nextRound d σ.1, d, if d then σ.2.2 + γ σ.1 σ.2.1 else σ.2.2 - finalKey γ σ.1 σ.2.1)
  next d σ y := (nextLevel d σ.1, σ.2.1, if d then y + finalKey γ (nextLevel d σ.1) σ.2.1 else y - γ (nextLevel d σ.1) σ.2.1)
  between z z' := (z'.1.castSucc, δ z'.1.castSucc (-z.2.2 + z'.2.2), z.2.2)
  solve d σ x := [if d then x - finalKey γ (nextLevel d σ.1) σ.2.1 else x + γ (nextLevel d σ.1) σ.2.1]
  rounds := rfl
  width := .inl rfl
  card_block := (pow_one _).symm
  flip_flip _ := by simp
  round_flip _ := rfl
  flip_eq := nofun
  sign_eq := nofun
  tag_point := nofun
  sign_injective _ _ _ := id
  sign_flip _ _ := rfl
  sign_point _ _ _ := rfl
  flip_injective _ _ _ _ h := by simpa using h
  round_point {d σ} := by revert d σ; apply ahead_cases <;> intro i k x <;> simp [before, ahead] <;> omega
  ahead_next {d σ} := by revert d σ; apply ahead_cases <;> intro i k x y <;> simp [ahead] <;> omega
  key_next _ _ _ := rfl
  point_next {d σ} := by revert d σ; apply ahead_cases <;> simp
  next_next {d σ} := by revert d σ; apply ahead_cases <;> simp
  between_point {σ} h h' := by
    obtain ⟨i, k, x⟩ := σ
    simp only [ahead, ite_true, Bool.false_eq_true, ite_false] at h h'
    obtain ⟨j, rfl⟩ : ∃ j : Fin 8, j.castSucc = i := ⟨⟨i, by omega⟩, rfl⟩
    simp [inverse j.castSucc (by omega) (by omega)]
  word_next_injective {d σ} _ y y' h := by cases d <;> simpa using h
  eq_of_key _ d σ τ hσ hτ key eq := by
    obtain ⟨i, k, x⟩ := σ
    obtain ⟨j, _, y⟩ := τ
    obtain rfl : k = _ := key
    obtain rfl : i = j := by
      have := congrArg (·.1.1) eq
      cases d <;> simp only [ahead, nextRound, ite_true, Bool.false_eq_true, ite_false] at this hσ hτ <;> omega
    cases d <;> simpa using eq
  pr_point_start k d z := by
    cases d
    · exact (Law.pr_mono _ fun _ h => eq_add_of_sub_eq (congrArg (·.2.2) h)).trans
        (mass_unif' (z.2.2 + finalKey γ (Fin.last 8) k)).le
    · exact (Law.pr_mono _ fun _ h => eq_sub_of_add_eq (congrArg (·.2.2) h)).trans (mass_unif' (z.2.2 - γ 0 k)).le
  length_solve _ _ _ := rfl
  walk_solve {d σ} _ x := by cases d <;> simp
  solve_walk {d σ} _ ys h := match ys, h with | [y], _ => by cases d <;> simp

/-- This network is the Even–Mansour cipher with random permutations. -/
theorem evenMansourNetwork_describes [Finite W] (γ : Fin 9 → K → W) (δ : Fin 9 → W → K) (inverse) :
    (evenMansourNetwork γ δ inverse).Describes (evenMansour γ) (idealCipher (Fin 8) W) where
  flip F mem := by
    obtain ⟨P, rfl⟩ := mem_support_law.1 mem
    rintro ⟨i, _ | _, x⟩ <;> simp [evenMansourNetwork, bothWays]
  cipher F _ k d x := by
    have zero : finalKey γ 0 k = 0 := finalKey_castSucc γ 0 k
    have last : finalKey γ (Fin.last 8) k = γ (Fin.last 8) k := ite_eq_left rfl
    let net := evenMansourNetwork γ δ inverse
    cases d
    · have := iterate_eq_foldr (f := fun σ => net.next false σ (F (net.point false σ))) (fun i x => (i, k, x + finalKey γ i k))
        (fun i y => F (i, false, y) - γ i.castSucc k) (fun i x => by simp [net, evenMansourNetwork]) (x - γ (Fin.last 8) k)
      rw [zero, last, add_zero, sub_add_cancel] at this
      exact (congrArg (·.2.2) this).symm
    · have := iterate_eq_foldl (f := fun σ => net.next true σ (F (net.point true σ))) (fun i x => (i, k, x + finalKey γ i k))
        (fun y i => F (i, true, y + γ i.castSucc k)) (fun i x => by simp [net, evenMansourNetwork]) x
      rw [zero, last, add_zero] at this
      exact (congrArg (·.2.2) this).symm
  likely T e valid := by
    classical
    obtain ⟨⟨i, d, x⟩, y⟩ := e
    simp only [agrees_append, agrees_cons, agrees_nil, and_true, idealCipher, pr_law]
    refine pr_div_le_of_symmetry fun y' ne =>
      ⟨fun P => Function.update P i (if d then Equiv.swap y y' * P i else P i * Equiv.swap y y'),
      fun P => by cases d <;> simp [mul_assoc], fun P contains eq => ⟨fun ⟨⟨j, e, u⟩, v⟩ mem => ?_, ?_⟩⟩
    · have holds := contains _ mem
      by_cases same : j = i
      swap
      · simpa [same] using holds
      subst same
      have old := (evenMansourNetwork γ δ inverse).mem_both.2 (.inl (List.mem_append_left [((j, d, x), y)] mem))
      have new := (evenMansourNetwork γ δ inverse).mem_both.2
        (.inl (List.mem_append_right T (List.mem_singleton_self ((j, d, x), y))))
      have agree {a b : Entry 8 Bool W} (ha : a ∈ (evenMansourNetwork γ δ inverse).both (T ++ [((j, d, x), y)]))
        (hb : b ∈ (evenMansourNetwork γ δ inverse).both (T ++ [((j, d, x), y)])) (h : a.1 = b.1) : a.2 = b.2 :=
          valid (z := a.1) ha (h ▸ hb)
      have h₁ := agree old new
      have h₂ := agree old (flip_mem_both new)
      have h₃ := agree (flip_mem_both old) new
      have h₄ := agree (flip_mem_both old) (flip_mem_both new)
      clear agree old new valid contains mem
      cases d <;> cases e <;>
        simp only [evenMansourNetwork, bothWays, Function.update_self, ite_true, Bool.false_eq_true, ite_false, Equiv.symm_apply_eq,
          Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.mk.injEq, Bool.not_true, Bool.not_false] at holds eq h₁ h₂ h₃ h₄ ⊢ <;>
        have := @(P j).injective <;> grind
    · cases d <;> simp_all [bothWays, Equiv.symm_apply_eq]

end SixRounds.Birthday
