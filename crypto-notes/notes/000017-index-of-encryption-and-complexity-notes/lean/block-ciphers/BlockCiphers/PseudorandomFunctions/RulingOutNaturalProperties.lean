import BlockCiphers.SchemeSecurity.Background.Translation.HardSumsAndProducts
import BlockCiphers.SchemeSecurity.Background.Translation.NaturalPropertiesAsAvoiders
import BlockCiphers.SchemeSecurity.WeakPseudorandomFunction.RestrictionToRandomPoints
import ThreeXors.ThreeObjects.MatrixAndFunction.SumOfIndependentCopies

/-! A secure pseudorandom function in NC¹ rules out natural properties against NC¹, because fixing the key preserves
the depth of a formula. -/

open scoped Classical

noncomputable section
namespace ThreeXors.Nat'
open ThreeXors ThreeXors.Bridge ThreeXors.Split Filter Pke Pke.Keys Pke.Split Pke.Natural Pke.BiasedNoise.Node

def fix {l n : ℕ} (k : V l) : Formula (Fin (l + l)) → Formula (Fin n)
  | .var i => if h : i.1 < l then .const (k ⟨i, h⟩) else if h : i.1 - l < n then .var ⟨_, h⟩ else .const 0
  | .const c => .const c
  | .gate op p q => .gate op (fix k p) (fix k q)
theorem fix_depth {l n : ℕ} (k : V l) (φ : Formula (Fin (l + l))) : (fix (n := n) k φ).depth = φ.depth := by
  induction φ with
  | var i => unfold fix; split; rfl; split <;> rfl
  | const c => rfl
  | gate op p q ih ih' => simp only [fix, Formula.depth, ih, ih']
theorem fix_val {l n : ℕ} (k : V l) (φ : Formula (Fin (l + l))) (x : V n) :
    (fix k φ).val x = φ.val (ThreeXors.append k (resize n l x)) := by
  induction φ with
  | var i =>
    unfold fix
    by_cases h : i.1 < l
    · rw [dite_eq_left h]; exact (show ThreeXors.append (a := l) (b := l) k (resize n l x) i = k ⟨i, h⟩ from dite_eq_left h).symm
    · by_cases h' : i.1 - l < n
      · rw [dite_eq_right h, dite_eq_left h']; exact ((dite_eq_right h).trans (dite_eq_left h')).symm
      · rw [dite_eq_right h, dite_eq_right h']; exact ((dite_eq_right h).trans (dite_eq_right h')).symm
  | const c => rfl
  | gate op p q ih ih' => simp only [fix, Formula.val, ih, ih']

theorem not_natural {F : Family} {q : ℕ} (sec : Secure F 1 q) (nc : InNC1 F) : ¬NaturalForNC1 := fun ⟨a, nat⟩ => by
  obtain ⟨e, he, keys⟩ := keys (subexp sec) (a + 1)
  obtain ⟨c, nc⟩ := nc
  obtain ⟨N, keys⟩ := eventually_atTop.1 keys
  obtain ⟨n, hn, nat⟩ := nat (c * (2 * e) + c) (N + 2)
  obtain ⟨A, circ, d, r⟩ := natural_iff.1 nat
  have long : n ≤ n ^ e := Nat.le_self_pow (by omega) n
  have prf := (keys n (by omega)).1.restrict (resize_injective long)
  have up : n ^ a ≤ n ^ (a + 1) := Nat.pow_le_pow_right (by omega) a.le_succ
  have adv := prf A (circ.mono (Nat.pow_le_pow_right two_pos up))
  have zero : (law fun (k : V (n ^ e)) (x : V n) => curryFamily F (n ^ e) k (resize n _ x)).pr (fun T => A T = 1) = 0 := by
    rw [pr_law, pr_unif, Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero, zero_div]
    intro k _
    obtain ⟨φ, deep, eq⟩ := nc (n ^ e)
    refine fun one => zero_ne_one ((r _ ⟨fix k φ, ?_, fun x =>
      ((congrArg (F _) (append_eq ..).symm).trans (eq _)).trans (fix_val k φ x).symm⟩).symm.trans one)
    · have h1 : n ^ e ≤ 2 ^ (2 * e * n.log2) := Nat.log2_eq_log_two ▸ pow_le_two_pow_mul_log le_rfl
        (Nat.log_pos one_lt_two (by omega))
      have h2 := log2_mono h1
      rw [Nat.log2_two_pow] at h2
      have := Nat.mul_le_mul_left c h2
      rw [fix_depth, add_mul, mul_assoc]
      omega
  rw [zero, zero_sub, abs_neg] at adv
  have two : 2 ≤ n ^ (a + 1) := le_trans (by omega) (Nat.le_self_pow a.succ_ne_zero n)
  have four : (1 : ℝ) / 2 ^ n ^ (a + 1) ≤ 1 / 2 ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two two)
  have := ((d.trans (le_abs_self _)).trans adv).trans four
  norm_num at this

end ThreeXors.Nat'
