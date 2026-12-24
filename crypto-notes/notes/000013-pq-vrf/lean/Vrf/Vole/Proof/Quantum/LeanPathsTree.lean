import Vrf.Vole.Proof.Quantum.PathTools
/-! # Correlated trees: the points that they read, and the rows of the verifier -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Function
variable {Z H : Type} {V : Z → Type} {I : Z → Prop} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} (a δ : Bits H)

theorem within_split {n : ℕ} {skip : Option (Idx n)} (h : ∀ p s, some p ≠ skip → Within I (T n p s)) (x) :
    Within I (split T n skip x) :=
  (within_all fun _ => within_ite (fun _ => within_pure _) (h _ _)).bind fun _ => within_pure _
theorem within_growTree (h : ∀ n p s, Within I (T n p s)) : ∀ n, Within I (growTree T a δ n)
  | 0 => within_pure _
  | n + 1 => (within_growTree h n).bind (within_split fun _ _ _ => h ..)
theorem within_revealTree (h : ∀ n p s, Within I (T n p s)) : ∀ n j, Within I (revealTree T a δ n j)
  | 0, _ => within_pure _
  | n + 1, _ => (within_revealTree h n _).bind fun _ => (h ..).bind fun _ => within_pure _
/-- The verifier expands no node on the hidden path. -/
theorem within_regrowTree : ∀ n (hid : Idx n) sib,
    (∀ m (l : m < n) p s, p ≠ (fun k => hid (k.castLE (Nat.succ_le_succ l.le))) → Within I (T m p s)) →
    Within I (regrowTree T n hid sib)
  | 0, _, _, _ => within_pure _
  | n + 1, hid, _, h => ((within_regrowTree n _ _ fun m l p s e => h m (by omega) p s e).bind
      (within_split fun p s e => h n (by omega) p s fun e' => e (congrArg some e'))).bind fun _ => within_pure _

variable (g : (z : Z) → V z) (T)
theorem bits_add_self (x : Bits H) : x + x = 0 := funext fun _ => CharTwo.add_self_eq_zero _
theorem two_cases (b : F2) : b = 0 ∨ b = 1 := by revert b; decide
/-- The sum of the opened leaves whose index differs from the hidden one in turn t. -/
def rowSum (n : ℕ) (hid : Idx n) (sib : Fin (n + 1) → Bits H) (t : Fin (n + 1)) : Bits H :=
  ∑ j with j t ≠ hid t, val g (regrowTree T n hid sib) j
theorem sum_snoc {n : ℕ} (f : Idx (n + 1) → Bits H) : ∑ j, f j = ∑ p : Idx n, ∑ b : F2, f (Fin.snoc p b) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 2) => F2).sum_comp, Fintype.sum_prod_type, sum_comm]; rfl
theorem val_regrow_succ (n : ℕ) (hid : Idx (n + 1)) (sib) (p : Idx n) (b : F2) (h : p ≠ Fin.init hid) :
    val g (regrowTree T (n + 1) hid sib) (Fin.snoc p b) = let y := val g (regrowTree T n (Fin.init hid) (Fin.init sib)) p
      val g (T n p y) + b • y := by
  have : (Fin.snoc p b : Idx (n + 1)) ≠ hid := fun e => h (by rw [← e, Fin.init_snoc])
  simp [regrowTree, split, val_ite, this, h]
theorem rowSum_castSucc (n : ℕ) (hid : Idx (n + 1)) (sib) (t : Fin (n + 1)) :
    rowSum T g (n + 1) hid sib t.castSucc = rowSum T g n (Fin.init hid) (Fin.init sib) t := by
  rw [rowSum, rowSum, sum_filter, sum_filter, sum_snoc]
  refine sum_congr rfl fun p _ => ?_
  simp only [Fin.snoc_castSucc]
  by_cases e : p t = hid t.castSucc
  · simp [e, Fin.init]
  · have h : p ≠ Fin.init hid := fun e' => e (by rw [e']; rfl)
    have e' : p t ≠ Fin.init hid t := e
    simp only [ne_eq, e, e', not_false_eq_true, if_true, val_regrow_succ T g n hid sib p _ h]
    refine (Fin.sum_univ_two _).trans ?_
    show _ + (0 : F2) • _ + (_ + (1 : F2) • _) = _
    rw [zero_smul, one_smul, add_zero, ← add_assoc, bits_add_self, zero_add]
/-- Row t is the sibling t plus a function of the siblings above it. -/
theorem rowSum_eq : ∀ (n : ℕ) (hid : Idx n) (sib sib' : Fin (n + 1) → Bits H) (t : Fin (n + 1)), (∀ k < t, sib k = sib' k) →
    rowSum T g n hid sib t + sib t = rowSum T g n hid sib' t + sib' t
  | 0, hid, sib, sib', t, _ => by
    have one (s : Fin 1 → Bits H) : rowSum T g 0 hid s t = s t := by
      obtain rfl := Fin.fin_one_eq_zero t
      rw [rowSum, sum_eq_single_of_mem (fun _ => hid 0 + 1) (by simp)]
      · exact if_neg fun e => by simpa using congrFun e 0
      · intro j hj e
        refine (e (funext fun k => ?_)).elim
        obtain rfl := Fin.fin_one_eq_zero k
        have := (mem_filter.1 hj).2
        revert this; generalize j 0 = x; generalize hid 0 = y; revert x y; decide
    rw [one, one, bits_add_self, bits_add_self]
  | n + 1, hid, sib, sib', t, h => by
    cases t using Fin.lastCases with
    | cast t =>
      rw [rowSum_castSucc, rowSum_castSucc]
      exact rowSum_eq n _ (Fin.init sib) (Fin.init sib') t fun k l => h _ (Fin.castSucc_lt_castSucc_iff.2 l)
    | last =>
      have e : Fin.init sib = Fin.init sib' := funext fun k => h _ (Fin.castSucc_lt_last k)
      have one (s : Fin (n + 2) → Bits H) : rowSum T g (n + 1) hid s (Fin.last _) = s (Fin.last _) +
          ∑ p ∈ univ.erase (Fin.init hid), ∑ b : F2, if b ≠ hid (Fin.last _) then
            (let y := val g (regrowTree T n (Fin.init hid) (Fin.init s)) p; val g (T n p y) + b • y) else 0 := by
        rw [rowSum, sum_filter, sum_snoc, ← add_sum_erase _ _ (mem_univ (Fin.init hid))]
        simp only [Fin.snoc_last]
        congr 1
        · rw [sum_eq_single (hid (Fin.last _) + 1) (fun b _ hb => if_neg (by
            revert hb; generalize hid (Fin.last _) = y; revert b y; decide)) (by simp), if_pos (by simp)]
          have : (Fin.snoc (Fin.init hid) (hid (Fin.last _) + 1) : Idx (n + 1)) ≠ hid := fun e => by
            simpa using congrFun e (Fin.last _)
          simp [regrowTree, this]
        · exact sum_congr rfl fun p hp => sum_congr rfl fun b _ => by rw [val_regrow_succ T g n hid s p b (ne_of_mem_erase hp)]
      rw [one, one, e, add_right_comm, bits_add_self, add_right_comm (sib' _), bits_add_self]
end Vrf.Vole
