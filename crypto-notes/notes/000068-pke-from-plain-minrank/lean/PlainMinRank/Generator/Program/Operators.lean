import PlainMinRank.Rules.Compression
import PlainMinRank.Rules.Noise

/-!
# Operators, and how they are merged (Section 23.1 and Step 3 of Lemma 23.5)

A masked value is recovered from the secret part of its mask by an operator, a sum of few multiplications on the left or on the
right. After many steps that would be a long product of operators, each of which multiplies the rank of the noise. But the secret
part commutes with the operators of lower order, and those can be merged into one. The paper merges in the pattern of a binary
counter. Here the same pattern is a recursion: two runs of order `k`, and one step that merges them, make a run of order `k + 1`.
-/

noncomputable section
namespace PlainMinRank.Program
open Complexity

variable {Z J P C ι : Type} [Fintype Z] [Fintype P]

/-- Multiplication by `G`, on the left or on the right. -/
def sided (left : Bool) : Matrix P P F2 →+ Matrix P P F2 →+ Matrix P P F2 :=
  bif left then AddMonoidHom.mul else AddMonoidHom.mul.flip

@[simp] theorem sided_true (G X : Matrix P P F2) : sided true G X = G * X := rfl

@[simp] theorem sided_false (G X : Matrix P P F2) : sided false G X = X * G := rfl

/-- A family of matrices for each side and each element of `Z`. -/
abbrev Tuple (Z J P : Type) := Bool × Z → J → Matrix P P F2

/-- An operator is a square table of matrices. It is itself a tuple, so operators act on operators. -/
abbrev Operator (Z P : Type) := Tuple Z (Bool × Z) P

/-- The action of an operator on a tuple. -/
def act : Operator Z P →+ Tuple Z J P →+ Tuple Z J P :=
  .mk' (fun V => .mk' (fun X e j => ∑ e', sided e'.1 (V e e') (X e' j)) fun _ _ => by
      funext e j; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])
    fun _ _ => AddMonoidHom.ext fun _ => funext fun e => funext fun j => Eq.trans
      (Finset.sum_congr rfl fun _ _ => DFunLike.congr_fun (map_add (sided _) _ _) _) Finset.sum_add_distrib

theorem act_apply (V : Operator Z P) (X : Tuple Z J P) (e j) : act V X e j = ∑ e', sided e'.1 (V e e') (X e' j) := rfl

/-- **Lemma 23.3.** The parentheses can be moved if the matrices of `V` commute with those of `X`. -/
theorem act_act {V O : Operator Z P} {X : Tuple Z J P} (h : ∀ e e' e'' j, V e e' * X e'' j = X e'' j * V e e') :
    act (act V O) X = act V (act O X) := by
  funext e j
  simp only [act_apply, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e'' _ => ?_)
  cases e'.1 <;> cases e''.1 <;> simp only [sided_true, sided_false]
  · rw [mul_assoc]
  · rw [mul_assoc, h, mul_assoc]
  · rw [← mul_assoc, ← h, mul_assoc]
  · rw [mul_assoc]

variable [DecidableEq P]

/-- The sums of products `A * T i * B` with `A` in the algebra `𝒜`. -/
def multiples (𝒜 : Subalgebra F2 (Matrix P P F2)) (T : ι → J → Matrix P P F2) : Submodule F2 (J → Matrix P P F2) :=
  .span F2 {F | ∃ A ∈ 𝒜, ∃ i B, F = fun j => A * T i j * B}

/-- Up to a compression family with inner dimensions `r`, the family `F` is such a sum. -/
def Explained (𝒜 : Subalgebra F2 (Matrix P P F2)) (T : ι → J → Matrix P P F2) (r : ℕ) (F : J → Matrix P P F2) : Prop :=
  ∃ E ∈ compression r r, F + E ∈ multiples 𝒜 T

variable {𝒜 : Subalgebra F2 (Matrix P P F2)} {T : ι → J → Matrix P P F2} {r r' : ℕ} {F F' : J → Matrix P P F2}

theorem code_le_multiples [Fintype ι] : code T ≤ multiples 𝒜 T :=
  code_le fun i => Submodule.subset_span ⟨1, 𝒜.one_mem, i, 1, by simp⟩

theorem sided_mem_multiples (h : F ∈ multiples 𝒜 T) (left : Bool) {A : Matrix P P F2} (hA : A ∈ 𝒜) :
    (fun j => sided left A (F j)) ∈ multiples 𝒜 T := by
  refine (Submodule.span_le (p := (multiples 𝒜 T).comap (((sided left A).compLeft J).toZModLinearMap 2))).2 ?_ h
  rintro _ ⟨A', hA', i, B, rfl⟩
  refine Submodule.subset_span ?_
  cases left
  · exact ⟨A', hA', i, B * A, funext fun j => mul_assoc _ _ _⟩
  · exact ⟨A * A', 𝒜.mul_mem hA hA', i, B, funext fun j => by simp [mul_assoc]⟩

/-- The terms can be collected, so that there is one for each `T i` and each element of a basis of `𝒜`. -/
theorem exists_of_mem_multiples [Fintype ι] [Fintype C] (b : Module.Basis C F2 𝒜) (h : F ∈ multiples 𝒜 T) :
    ∃ B : ι × C → Matrix P P F2, F = fun j => ∑ k, (b k.2).1 * T k.1 j * B k := by
  classical
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, hA, i, B, rfl⟩ := h
    refine ⟨fun k => if k.1 = i then b.repr ⟨A, hA⟩ k.2 • B else 0, funext fun j => ?_⟩
    have : ∑ c, b.repr ⟨A, hA⟩ c • (b c).1 = A := by
      simpa only [map_sum, map_smul, Subalgebra.coe_val] using congrArg 𝒜.val (b.sum_repr ⟨A, hA⟩)
    conv_lhs => rw [← this]
    simp [Fintype.sum_prod_type_right, Finset.sum_mul]
  | zero => exact ⟨0, funext fun _ => by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨B, rfl⟩, B', rfl⟩ := And.intro h h'
    exact ⟨B + B', funext fun _ => by simp [mul_add, Finset.sum_add_distrib]⟩
  | smul c _ _ h =>
    obtain ⟨B, rfl⟩ := h
    exact ⟨c • B, funext fun _ => by simp [Finset.smul_sum]⟩

namespace Explained

theorem of_noise (h : F ∈ compression r r) : Explained 𝒜 T r F := ⟨F, h, by simp [ZModModule.add_self]⟩

theorem of_mem_code [Fintype ι] (h : F ∈ code T) : Explained 𝒜 T 0 F :=
  ⟨0, zero_mem_compression, by simpa using code_le_multiples h⟩

theorem congr (h : Explained 𝒜 T r F) (eq : F' = F) : Explained 𝒜 T r F' := eq ▸ h

theorem mono (h : Explained 𝒜 T r F) (le : r ≤ r') : Explained 𝒜 T r' F := h.imp fun _ h => ⟨compression_mono le le h.1, h.2⟩

theorem add (h : Explained 𝒜 T r F) (h' : Explained 𝒜 T r' F') : Explained 𝒜 T (r + r') (F + F') := by
  obtain ⟨E, small, h⟩ := h
  obtain ⟨E', small', h'⟩ := h'
  exact ⟨E + E', add_mem_compression small small', add_add_add_comm F E F' E' ▸ add_mem h h'⟩

/-- A relation with a coefficient 1 can be solved for that family. -/
theorem of_combination {R : Type} [Fintype R] [Fintype ι] {F : Option R → J → Matrix P P F2} {φ : Option R → F2}
    (one : φ none = 1) (others : ∀ r, F (some r) ∈ code T) (h : Explained 𝒜 T r (codeword F φ)) : Explained 𝒜 T r (F none) := by
  refine (h.add (of_mem_code (code_le others (codeword_mem _ fun r => φ (some r))))).congr ?_
  rw [codeword, Fintype.sum_option, one, one_smul]
  exact (add_add_cancel_right _ _).symm

theorem sum {κ : Type} (s : Finset κ) {F : κ → J → Matrix P P F2} (h : ∀ k, Explained 𝒜 T r (F k)) :
    Explained 𝒜 T (s.card * r) fun j => ∑ k ∈ s, F k j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_noise zero_mem_compression
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk, Finset.card_insert_of_notMem hk]
    exact ((h k).add ih).mono (by rw [Nat.succ_mul, add_comm])

theorem sided (h : Explained 𝒜 T r F) (left : Bool) {A : Matrix P P F2} (hA : A ∈ 𝒜) :
    Explained 𝒜 T r fun j => sided left A (F j) := by
  obtain ⟨E, small, h⟩ := h
  refine ⟨fun j => Program.sided left A (E j), ?_, by simpa only [Pi.add_def, map_add] using sided_mem_multiples h left hA⟩
  cases left
  · simpa using mul_mul_mem_compression small (1 : Matrix P P F2) A
  · simpa using mul_mul_mem_compression small A (1 : Matrix P P F2)

end Explained

/-! ## Runs -/

/-- The number of steps in a run of order `k`. -/
def steps : ℕ → ℕ
  | 0 => 0
  | k + 1 => steps k + steps k + 1

theorem steps_add_one (k : ℕ) : steps k + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps]; omega

/-- The order of the two runs that are merged by step `s` of a run of order `k`. -/
def order : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, s => if s < steps k then order k s else if s < steps k + steps k then order k (s - steps k) else k

theorem order_le (k s : ℕ) : order k s ≤ k - 1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => have := ih s; have := ih (s - steps k); rw [order]; split_ifs <;> omega

variable [DecidableEq Z]

/-- The one operator into which the operators `O s` of a run are merged. -/
def merged : ℕ → (ℕ → Operator Z P) → Operator Z P
  | 0, _ => fun e e' => if e = e' then 1 else 0
  | k + 1, O => act (merged k O) (act (merged k fun s => O (s + steps k)) (O (steps k + steps k)))

theorem merged_mem (k : ℕ) {O : ℕ → Operator Z P} (h : ∀ s < steps k, ∀ e e', O s e e' ∈ 𝒜) (e e') : merged k O e e' ∈ 𝒜 := by
  have closed {V O : Operator Z P} (hV : ∀ e e', V e e' ∈ 𝒜) (hO : ∀ e e', O e e' ∈ 𝒜) (e e') : act V O e e' ∈ 𝒜 :=
    𝒜.sum_mem fun c _ => by cases c.1; exacts [𝒜.mul_mem (hO _ _) (hV _ _), 𝒜.mul_mem (hV _ _) (hO _ _)]
  induction k generalizing O e e' with
  | zero => simp only [merged]; split_ifs; exacts [𝒜.one_mem, 𝒜.zero_mem]
  | succ k ih =>
    rw [steps] at h
    exact closed (ih fun s _ => h s (by omega)) (closed (ih fun s _ => h _ (by omega)) (h _ (by omega))) e e'

/-- If each `O s` recovers `X s` from `X (s + 1)`, then the merged operator recovers the first from the last. The rank of the
noise grows by a factor that is exponential in the order of the run, and not in its length. -/
theorem merged_recovers {θ : ℕ} (tower : ℕ → Subalgebra F2 (Matrix P P F2))
    (mono : Monotone tower) (below : ∀ i, tower i ≤ 𝒜) (k : ℕ) (O : ℕ → Operator Z P) (X : ℕ → Tuple Z J P)
    (h : ∀ s < steps k, (∀ e e', O s e e' ∈ tower (order k s + 1)) ∧
      (∀ A ∈ tower (order k s), ∀ e j, A * X (s + 1) e j = X (s + 1) e j * A) ∧
      ∀ e, Explained 𝒜 T θ ((act (O s) (X (s + 1)) + X s) e)) (e : Bool × Z) :
    Explained 𝒜 T ((3 * Fintype.card (Bool × Z)) ^ (k + 1) * θ) ((act (merged k O) (X (steps k)) + X 0) e) := by
  induction k generalizing O X e with
  | zero =>
    have : act (merged 0 O) (X 0) = X 0 := funext fun e => funext fun j =>
      (Finset.sum_eq_single e (fun e' _ ne => by simp [merged, ne.symm]) (by simp)).trans (by cases e.1 <;> simp [merged])
    rw [steps, this, ZModModule.add_self]
    exact .of_noise zero_mem_compression
  | succ k ih =>
    rw [steps] at h
    have first (s) (hs : s < steps k) := h s (by omega)
    have second (s) (hs : s < steps k) := h (s + steps k) (by omega)
    have last := h (steps k + steps k) (by omega)
    simp +contextual only [order, Nat.add_lt_add_iff_right, Nat.not_lt.2 (Nat.le_add_left _ _), lt_irrefl, ite_true, ite_false,
      Nat.add_sub_cancel] at first second last
    have lower {s} (hs : s < steps k) : order k s + 1 ≤ k := by
      cases k
      exacts [(Nat.not_lt_zero s hs).elim, Nat.succ_le_succ (order_le _ s)]
    have mem₁ := merged_mem k fun s hs e e' => mono (lower hs) ((first s hs).1 e e')
    have mem₂ := merged_mem (O := fun s => O (s + steps k)) k fun s hs e e' => mono (lower hs) ((second s hs).1 e e')
    have apply {V : Operator Z P} {Y : Tuple Z J P} {r} (hV : ∀ e e', V e e' ∈ tower k) (hY : ∀ e, Explained 𝒜 T r (Y e)) (e) :
        Explained 𝒜 T (Fintype.card (Bool × Z) * r) (act V Y e) := .sum _ fun e' => (hY e').sided _ (below k (hV e e'))
    have run₂ := ih (fun s => O (s + steps k)) (fun s => X (s + steps k)) (by simpa only [add_right_comm _ 1] using second)
    convert ((ih O X first e).add (apply mem₁ (fun e => (run₂ e).add (apply mem₂ last.2.2 e)) e)).mono ?_ using 1
    · rw [merged, steps, act_act fun e e' => last.2.1 _ (mem₁ e e'), act_act fun e e' => last.2.1 _ (mem₂ e e'), ← Pi.add_def]
      funext j
      simp only [map_add, Pi.add_apply, zero_add]
      have cancel {V : Type} [AddCommGroup V] [Module F2 V] (a b c d : V) : a + d = b + d + (c + b + (a + c)) := by cancel_pairs
      exact cancel _ _ _ _
    · have pos : 0 < Fintype.card (Bool × Z) := Fintype.card_pos_iff.2 ⟨e⟩
      generalize Fintype.card (Bool × Z) = n at pos
      have grows := Nat.mul_le_mul_left n (Nat.mul_le_mul_right θ (Nat.le_self_pow k.add_one_ne_zero (3 * n)))
      rw [pow_succ _ (k + 1)]
      nlinarith only [grows, Nat.le_mul_of_pos_left ((3 * n) ^ (k + 1) * θ) pos, Nat.zero_le (n * (n * θ))]

end PlainMinRank.Program
