import PermutablePRP.Cipher.Attackers
import PermutablePRP.Cipher.Close
import PermutablePRP.Cipher.Efficiency
import PermutablePRP.Puncturing

/-!
# The cipher is a strong PRP

Two things about the cipher matter here. It answers a query in either direction from a few values of `F_k`, so by Lemma 8.1
we may replace `F_k` by a uniform function. And a uniform function gives an almost uniform permutation (Lemma 8.2).
-/

noncomputable section
namespace PermutablePRP.Sampler
open Complexity Cryptography Equiv Finset Hybrids Experiment Tests.AttacksCipher

variable (sampler : Sampler) {G : ∀ lam, Str lam → Str lam × Str lam} {α : Type} {e : α → Tree} {lam N S : α → ℕ}

/-- A query in either direction is answered in polynomial time from the seeds. -/
theorem otime_oracle (tree : ∀ a, Seeds (lam a)) {query : ∀ a, Str (Nat.clog 2 (N a) + 1)} (hlam : PTime e lam)
    (hN : BTime e N) (hquery : PTime e query) :
    OTime e (fun a => cipherOracle (sampler.perm (N a) (values (tree a))) (query a)) fun a => seedOracle (tree a) :=
  have point : BTime (ext e fun a => Binary (Fin (N a))) fun p => p.2.val.val := PTree.snd .self
  otime_cipherOracle hN hquery (sampler.otime_perm hlam.weaken (PTime.weaken hN) point)
    (sampler.otime_perm_symm hlam.weaken (PTime.weaken hN) point)

/-- The reduction has a polynomial size and a polynomial loss. -/
theorem oracle_advantage_le (C : Tests) (k : ℕ) (hG : Efficient G) (hlam : PTime e lam) (hN : BTime e N) (hS : PTime e S) :
    ∃ s, PBound e s ∧ ∀ a ε (D : Perm (Fin (N a)) → ℝ), 0 ≤ ε → C.FooledBy (G (lam a)) (s a) ε → C.AttacksCipher k D (S a) →
      |(law fun key => sampler.perm (N a) (values (ggm (G (lam a)) key))).ex D - (unif _).ex D| ≤ s a * ε + 1 / 2 ^ lam a := by
  have hℓ := sampler.ptime_leaves hlam hN
  have hw : PTime e fun a => Nat.clog 2 (N a) := BTime.clog (.const 2) hN
  let n (a : α) := levels (width (N a) + width (N a)) (sampler.leaves (lam a) (N a))
  have hn : PTime e n := ((hw.addNat hw).addNat hℓ.log2).addNat (.const 2)
  obtain ⟨c, hc, circuit⟩ := hasOracleCirc_splice hG (fun a tree => cipherOracle (sampler.perm (N a) (values tree)))
    hlam hn hw.succ hw (sampler.otime_oracle _ (hlam.pull _ (PTree.fst .self)) (PTime.pull hN _ (PTree.fst .self)) PTime.var)
  let t (a : α) := (S a + c a + 2 * Nat.clog 2 (N a) + n a + (lam a + (lam a + lam a)) + 3) ^ k
  have ht : PBound e t := by unfold t; ptime
  refine ⟨fun a => t a + 12 * (t a * lam a) + n a * t a, by ptime, fun a ε D nonneg fooled attacks => ?_⟩
  -- The experiment of Lemma 8.1 may read every value, and it ignores the punctured key.
  let E : Experiment (lam a) _ _ (Perm (Fin (N a))) := ⟨fun _ => univ, fun F _ => sampler.perm (N a) F,
    fun F F' same => ⟨rfl, by rw [funext fun x => same x (mem_univ x)]⟩⟩
  have function := E.advantage_le (D := D) (t := t a) (fun j hj => attacks.lazy (circuit a j hj) (by simp [n]))
    (fooled.mono (Nat.le_add_right ..) le_rfl) nonneg
  rw [show E.ideal = law (sampler.perm (N a)) from Law.bind_congr _ fun F => by simp [E], ← mul_assoc] at function
  have permutation := (sampler.close_perm (lam a) (N a)).abs_ex_sub_le (fun π => (attacks.between π).1) fun π => (attacks.between π).2
  exact (abs_sub_le _ _ _).trans (add_le_add
    (function.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left ..) nonneg)) permutation)

variable {L : Level} [L.IsStandard]

/-- The cipher is pseudorandom to any class of attackers that the generator fools. -/
theorem pseudorandom {C : Tests} (k : ℕ) (hG : Efficient G) (secure : L fun lam => C.FooledBy (G lam)) :
    L fun lam S ε => ∀ N ≤ 2 ^ S, ∀ D, C.AttacksCipher k D S →
      |(law fun key => sampler.perm N (values (ggm (G lam) key))).ex D - (unif _).ex D| ≤ ε := by
  have short : Bounded (ext enc fun _ : ℕ => ℕ) fun p => {N : Binary ℕ // N.val ≤ 2 ^ p.2} :=
    let ⟨b, hb, le⟩ := SmallIf.le_binary (e := ext enc fun _ : ℕ => ℕ) (.powNat (.const 2) PTime.var)
    ⟨b, hb, fun p N => le p N.1 N.2⟩
  obtain ⟨s, hs, bound⟩ := sampler.oracle_advantage_le (e := ext (ext enc fun _ : ℕ => ℕ) fun p => {N : Binary ℕ // N.val ≤ 2 ^ p.2})
    (lam := fun a => a.1.1) (S := fun a => a.1.2) (N := fun a => a.2.1.val) C k hG (by ptime) (PTree.snd .self) (by ptime)
  -- One polynomial in `lam` and `S` serves for all `N ≤ 2 ^ S`.
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le short
  refine Level.of_reduces (Level.and secure (Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)) (by monotonic) (by monotonic))
    (.of_polynomial_loss (fun lam S => b ⟨lam, S⟩) (fun lam S => b ⟨lam, S⟩ + 1)
      (.of_forall fun lam S ε pos ⟨fooled, tiny⟩ N hN D attacks => ?_) (hb.add (hb.add (.const 1))) (by monotonic)
      monotonic_advantage)
  have le := le ⟨⟨lam, S⟩, ⟨N⟩, hN⟩
  refine (bound ⟨⟨lam, S⟩, ⟨N⟩, hN⟩ ε D pos.le (fooled.mono le le_rfl) attacks).trans ?_
  rw [Nat.cast_succ, add_one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) pos.le) tiny

/-- **The cipher is a strong PRP.** -/
theorem strongPRP (hG : Efficient G) (secure : L fun lam => Tests.classical.FooledBy (G lam)) :
    L fun lam S ε => ∀ N ≤ 2 ^ S, StrongPRP (fun key => sampler.perm N (values (ggm (G lam) key))) S ε :=
  Level.imp (sampler.pseudorandom 7 hG secure) monotonic_advantage <| .of_forall fun lam S ε secure N hN D circuit => by
    simpa only [Law.pr_eq, idealPermutation, ex_law] using secure N hN _ (.of_circuit circuit)

end PermutablePRP.Sampler
