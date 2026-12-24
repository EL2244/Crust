import GraphIsomorphism.Groups.Gamma
import GraphIsomorphism.Halving.Recurrence

/-!
# The two recursions together

Luks's recursion makes queries, and the halving recursion answers them. The results of this file have no oracle. They
say that an instance can be solved in polynomial time once the input is padded to the length `2 ^ (log n · log d)`,
where `d = n` unless the group is in `Γ_d`.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups

variable {α : Type} {e : α → Tree} {m n n' d d' : α → ℕ}

/-- The code of the input is long enough to allow for time `n ^ O(log d)`. -/
def HasTime (e : α → Tree) (n d : α → ℕ) : Prop := PBound e fun a => 2 ^ (lg (n a) * lg (d a))

theorem HasTime.pull (h : HasTime e n d) {α' : Type} {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    HasTime e' (fun a => n (φ a)) fun a => d (φ a) := PBound.pull h φ hφ

theorem HasTime.of_pow (hn : PBound e n) (hd : PBound e d) (h : PBound e fun a => n a ^ Nat.log 2 (d a)) :
    HasTime e n d := by
  have le (n k : ℕ) : (2 ^ Nat.log 2 n) ^ k ≤ n ^ k + 1 := by
    obtain rfl | ne := eq_or_ne n 0
    · simp
    · exact Nat.le_succ_of_le (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ne) k)
  refine ((((h.add (.const 1)).mul ((hn.pow 1).add (.const 1))).mul ((hd.pow 1).add (.const 1))).mul (.const 2)).of_le
    fun a => le_trans (le_of_eq ?_) (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (Nat.mul_le_mul (le ..) (le ..)) (le ..)))
  simp only [lg, ← pow_mul, ← pow_add, ← pow_succ]
  congr 1
  ring

/-- Either parameter may be replaced by a polynomial in it. -/
theorem HasTime.mono (h : HasTime e n d) (k : ℕ) (hn : ∀ a, n' a ≤ (n a + 2) ^ (k + 1))
    (hd : ∀ a, d' a ≤ (d a + 2) ^ (k + 1)) : HasTime e n' d' := by
  have le {m n : ℕ} (h : m ≤ (n + 2) ^ (k + 1)) : lg m ≤ (k + 1) * (lg n + lg n) := by
    refine (lg_le_of_le_pow k.succ_pos h).trans (Nat.mul_le_mul_left _ (lg_le_of_lt (Nat.add_pos_left (lg_pos n) _) ?_))
    have := Nat.mul_le_mul_right (2 ^ lg n) (Nat.le_self_pow (lg_pos n).ne' 2)
    have := Nat.le_self_pow (lg_pos n).ne' 2
    have := lt_two_pow_lg n
    rw [pow_add]
    omega
  refine (PBound.pow h (4 * (k + 1) ^ 2)).of_le fun a => ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right Nat.two_pos ((Nat.mul_le_mul (le (hn a)) (le (hd a))).trans_eq (by ring))

theorem le_add_two_pow (n k : ℕ) : n ≤ (n + 2) ^ (k + 1) :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow k.succ_ne_zero _)

theorem HasTime.pow_lg (h : HasTime e n d) : PBound e fun a => d a ^ lg (n a) :=
  PBound.of_le h fun a => (Nat.pow_le_pow_left (lt_two_pow_lg (d a)).le _).trans (pow_mul' ..).ge

theorem HasTime.pow_log (h : HasTime e n d) : PBound e fun a => n a ^ Nat.log 2 (d a) :=
  PBound.of_le h fun a => (Nat.pow_le_pow_left (lt_two_pow_lg (n a)).le _).trans <|
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _)).trans (pow_mul ..).ge

/-- In time `n ^ O(log d)`, queries on `min(d, n) + 4` points are answered by Corollary 12.4. -/
theorem HasTime.resources (schreier : Schreier) (cameron : Cameron) (time : HasTime e n d) (hn : PTime e n)
    (hd : PTime e d)
    (two : ∀ a, 2 ≤ d a) : Luks.Resources (fun _ => .silent) e d n (fun a => min (d a) (n a) + 4) fun _ => 0 :=
  have le {m n : ℕ} (h : m ≤ n) : m + 4 ≤ (n + 2) ^ 2 := by nlinarith
  ⟨hd, two, time.pow_lg, answers schreier cameron (by polytime) (fun _ => by omega)
    (time.mono 1 (fun _ => le (min_le_right ..)) fun _ => le (min_le_left ..)).pow_lg, .const 0⟩

variable {V Ω L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)]
  [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)] [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)]

/-- **Theorem 1.1.** By Cameron's theorem every group is tame with `d = n`, and its thickness is at most `n`. -/
theorem ptime_solution (schreier : Schreier) (cameron : Cameron) {I : ∀ a, Instance (V a) (Ω a) (L a)}
    (time : HasTime e n n) (hn : PTime e n) (hΩ : Listed e Ω) (act : PAct e V Ω) (hI : PTime e I)
    (size : ∀ a, Fintype.card (V a) ≤ n a ∧ Fintype.card (Ω a) ≤ n a) (inv : ∀ a, Invariant (I a).group (I a).window) :
    PTime e fun a => (I a).solution :=
  let ⟨_, tame⟩ := cameron.tame
  have time : HasTime e n fun a => n a + 2 := time.mono 0 (fun _ => le_add_two_pow ..) (by simp)
  have resources := time.resources schreier cameron hn (by polytime) fun _ => Nat.le_add_left ..
  (Luks.strings schreier resources hΩ act hI (fun a => (size a).2) inv
    (fun a => (tame (n a + 2) (Nat.le_add_left ..) _).mono le_rfl le_rfl (Nat.succ_pos _) (Nat.le_add_right ..))
    fun a => thickness_le_of_degree_le _ (Nat.le_add_left ..)
      (by have := (size a).1; rw [Nat.card_eq_fintype_card]; omega)).ptime

/-- **Theorem 1.3.** A group in `Γ_d` is tame with this `d`, and its thickness is at most `d`. -/
theorem ptime_solution_of_inGamma (schreier : Schreier) (gns : GroheNeuenSchweitzer)
    {I : ∀ a, Instance (V a) (V a) (L a)}
    (time : HasTime e (fun a => Fintype.card (V a)) d) (hV : Listed e V) (hd : PTime e d) (two : ∀ a, 2 ≤ d a)
    (hI : PTime e I) (inv : ∀ a, Invariant (I a).group (I a).window) (gamma : ∀ a, InGamma (d a) (I a).group) :
    PTime e fun a => (I a).solution :=
  let ⟨_, tame⟩ := gns.tame
  have resources := time.resources schreier gns.cameron (.fintypeCard hV) hd two
  (Luks.strings schreier resources hV .self hI (fun _ => le_rfl) inv
    (fun a => tame _ (two a) _ (gamma a) _) fun a => by
      have := (gamma a).thickness_le
      have := thickness_le_of_degree_le (d := Fintype.card (V a) + 4) (I a).group (by omega) (by simp)
      omega).ptime

/-- The same for a matrix, if the group is of Young type and its action on the rows is in `Γ_d`. -/
theorem ptime_solution_of_youngType (schreier : Schreier) (gns : GroheNeuenSchweitzer)
    {I : ∀ a, Instance (V a) (V a × V a) (L a)} {D : ∀ a, Finset (V a)}
    (time : HasTime e (fun a => Fintype.card (V a)) d)
    (hV : Listed e V) (hd : PTime e d) (two : ∀ a, 2 ≤ d a) (hI : PTime e I) (hD : PTime e D)
    (young : ∀ a, YoungType (I a).group (I a).window (D a)) (gamma : ∀ a, InGamma (d a) (induced (I a).group (D a))) :
    PTime e fun a => (I a).solution :=
  let ⟨_, tame⟩ := gns.tame
  have time : HasTime e (fun a => (Fintype.card (V a) + 2) ^ 2) d :=
    time.mono 1 (fun _ => le_rfl) fun _ => le_add_two_pow ..
  have resources := time.resources schreier gns.cameron (by polytime) hd two
  (Luks.matrices schreier resources hV hV .self hI hD
    (fun _ => ⟨by rw [Fintype.card_prod]; nlinarith, le_add_two_pow _ 1⟩) young
    (fun a => tame _ (two a) _ (gamma a) _) fun a => by
      have := (gamma a).thickness_le
      have := thickness_induced_le (G := (I a).group) (Nat.le_add_left 4 _)
        (Nat.le_add_right_of_le ((D a).card_le_univ.trans (show _ ≤ (_ + 2) ^ 2 from le_add_two_pow _ 1)))
      omega).ptime

end GraphIsomorphism
