import BlockCiphers.PseudorandomFunctions.RulingOutNaturalProperties
import BlockCiphers.SchemeSecurity.PseudorandomTables.NoPropertyAgainstForms
import BlockCiphers.SchemeSecurity.HintProblem.HintingAndKeyDependence

/-! A natural property on n bits yields one of the same size on more bits. So to exclude properties of every
quasi-polynomial size it suffices to exclude those of size 2^(n^(1/q)) for a single q. -/

open scoped Classical

noncomputable section
namespace PropertySize
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Split Pke.Natural

def cut {m : ℕ} (n : ℕ) : Formula (Fin m) → Formula (Fin n)
  | .var i => if h : i.1 < n then .var ⟨i, h⟩ else .const 0
  | .const c => .const c
  | .gate op l r => .gate op (cut n l) (cut n r)
def ext {n : ℕ} (m : ℕ) (x : V n) : V m := fun i => if h : i.1 < n then x ⟨i, h⟩ else 0
theorem cut_depth {m n : ℕ} (φ : Formula (Fin m)) : (cut n φ).depth = φ.depth := by
  induction φ with
  | var i => unfold cut; split <;> rfl
  | const c => rfl
  | gate op p q ih ih' => simp only [cut, Formula.depth, ih, ih']
theorem cut_val {m n : ℕ} (φ : Formula (Fin m)) (x : V n) : (cut n φ).val x = φ.val (ext m x) := by
  induction φ with
  | var i =>
    unfold cut
    by_cases h : i.1 < n
    · rw [dite_eq_left h]; exact (show ext m x i = x ⟨i, h⟩ from dite_eq_left h).symm
    · rw [dite_eq_right h]; exact (show ext m x i = 0 from dite_eq_right h).symm
  | const c => rfl
  | gate op p q ih ih' => simp only [cut, Formula.val, ih, ih']
theorem ext_inj {n m : ℕ} (h : n ≤ m) : Function.Injective (ext (n := n) m) := fun x y e => funext fun i => by
  have := congrFun e ⟨i.1, lt_of_lt_of_le i.2 h⟩
  simpa only [ext, i.2, dite_true] using this

/-- For m ≥ n, a property on n bits gives a property on m bits of equal size against equal depth. -/
theorem lift {n m D S : ℕ} (h : n ≤ m) (nat : Natural (n := n) (IsFormula D) S) : Natural (n := m) (IsFormula D) S := by
  obtain ⟨A, circ, d, r⟩ := natural_iff.1 nat
  refine natural_iff.2 ⟨fun T => A fun x => T (ext m x), circ.comp_proj (f := fun (T : V m → F2) x => T (ext m x)) (.pi fun x => IsProj.apply _), ?_, ?_⟩
  · have := law_restrict (Ω := F2) (ext_inj h)
    rw [← this, pr_law] at d
    exact d
  · rintro T ⟨φ, deep, eq⟩
    exact r _ ⟨cut n φ, (cut_depth φ).trans_le deep, fun x => (eq _).trans (cut_val φ x).symm⟩

/-- The exponent in NoPropertyAgainstFormulas does not matter: every exponent follows from size 2^(n^(1/q)). -/
theorem delta_free {q : ℕ} (h : NoPropertyAgainstFormulas 1 q) (a b : ℕ) (hb : 0 < b) : NoPropertyAgainstFormulas a b := by
  obtain ⟨d, N, h⟩ := h
  refine ⟨d * (a * q + 1) + d, N + 2, fun n hn k hk nat => ?_⟩
  have long : n ≤ n ^ (a * q + 1) := Nat.le_self_pow (by omega) n
  have k1 : k ≤ n ^ a := (Nat.le_self_pow hb.ne' k).trans hk
  refine h (n ^ (a * q + 1)) (by omega) k ?_ (natural_mono (lift long nat) le_rfl fun T ⟨φ, deep, eq⟩ => ⟨φ, deep.trans ?_, eq⟩)
  · rw [pow_one]
    refine (Nat.pow_le_pow_left k1 q).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · generalize a * q + 1 = e
    have h1 : n ^ e ≤ 2 ^ ((n.log2 + 1) * e) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_log2_self (n := n)).le _
    have h2 := log2_mono h1
    rw [Nat.log2_two_pow] at h2
    have := Nat.mul_le_mul_left d h2
    nlinarith [Nat.zero_le (d * n.log2)]

theorem of_not (h : ¬NaturalForNC1) (a b : ℕ) (hb : 0 < b) : NoPropertyAgainstFormulas a b := by
  refine delta_free (q := 1) ?_ a b hb
  by_contra no
  refine h ⟨1, fun c N => ?_⟩
  by_contra all
  refine no ⟨c, N, fun n hn k hk nat => all ⟨n, hn, natural_mono nat (Nat.pow_le_pow_right two_pos (by simpa using hk)) fun _ h => h⟩⟩

theorem prf {F q} (nc : InNC1 F) (sec : Secure F 1 q) (a b : ℕ) (hb : 0 < b) : NoPropertyAgainstFormulas a b :=
  of_not (ThreeXors.Nat'.not_natural sec nc) a b hb

end PropertySize
