import ThreeXors.PublicKeys.Obfuscation.ObfuscatorFromBiasedEncodings

/-! # Obfuscation from an encoding and a generator

Theorem 14.3 gives an obfuscator for each public string that passes the test. This string becomes a part of the common
random string, as in Theorem 29.11(b). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Pke.Schemes

/-- There are polynomial-time obfuscators for every index and all numbers l of inputs and t of gates, and an exponent i
with the following property. If the encoding X saves the i-th power of l, t and the size of the short code, and X and G
are (S, ε)-secure, then all strings but a fraction 3 · 2^-J give a perfectly correct and secure obfuscator. Size and
advantage lose a factor 2^(i n), and the advantage a further 2^l. -/
theorem obfFamily {γ : Type} {e : γ → Unif.Tree} {n p J w : γ → ℕ} {Q : (Σ a, V (w a)) → Prop}
    {n₁ n₂ d σ N c : {x // Q x} → ℕ} {Ω K K' A R : Spaces {x // Q x}}
    {X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x)}
    {G : ∀ x, V (N x) → V (N x) × F2} {small : {x // Q x} → Unif.Tree} (k : ℕ) (hw : PTime e w)
    (hn : PTime e fun a => 2 ^ n a) (hQ : PDec (ext e fun a => V (w a)) Q)
    (tables : UTables (sub (ext e fun a => V (w a)) Q) X σ) (le : PTree (sub (ext e fun a => V (w a)) Q) small)
    (rows : PTime small n₁) (cols : PTime small n₂) (scale : PTime small fun x => n x.1.1)
    (hp : PTime small fun x => 2 ^ p x.1.1) (hJ : PTime small fun x => J x.1.1) (step : UStep small G c) :
    ∃ i, ExistsUPub (fun a : γ × ℕ × ℕ => Unif.Tree.node (e a.1) (Coded.enc a.2)) (fun a => a.2.1) (fun a => a.2.2)
      fun a _ _ _ O =>
      ∀ ℓ S S' (ε : ℝ), (Rare (J a.1) fun y : V (w a.1) => ¬Q ⟨a.1, y⟩) → (S' + 1) * 2 ^ (i * n a.1) ≤ S →
      (∀ y (h : Q ⟨a.1, y⟩), let x : {x // Q x} := ⟨⟨a.1, y⟩, h⟩
        (ext e (fun a => V (w a)) ⟨a.1, y⟩).size + (2 * a.2.1 + 2 * a.2.2 + 5) ≤ 2 ^ (k * n a.1) ∧
        ((small x).size + (2 * a.2.1 + 2 * a.2.2 + 5)) ^ i ≤ 2 ^ ℓ ∧
        (X x).Correct (2 ^ p a.1) (1 / 2 ^ p a.1) ∧ 0 < σ x ∧
        σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ ≤ 2 ^ (n₁ x + n₂ x) ∧
        (X x).Secure S ε ∧ Pseudorandom S ε (G x)) →
      Good O S' (2 ^ a.2.1 * ((2 ^ (i * n a.1) : ℕ) * ε)) (1 / 2 ^ J a.1 + 1 / 2 ^ J a.1 + 1 / 2 ^ J a.1) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Add l and t to the index, and to both the code and the short code.
  let e' (a : γ × ℕ × ℕ) : Unif.Tree := .node (e a.1) (Coded.enc a.2)
  have first : PTree e' fun a => e a.1 := PTree.self.fst
  have ht : PTime e' fun a => a.2 := PTree.self.snd
  let Q' (x : Σ a : γ × ℕ × ℕ, V (w a.1)) : Prop := Q ⟨x.1.1, x.2⟩
  have drop : PTree (ext e' fun a => V (w a.1)) fun x => ext e (fun a => V (w a)) ⟨x.1.1, x.2⟩ :=
    first.ext_map fun a => V (w a)
  have hQ' : PDec (ext e' fun a => V (w a.1)) Q' := hQ.pull _ drop
  let ψ (x : {x // Q' x}) : {x // Q x} := ⟨⟨x.1.1.1, x.1.2⟩, x.2⟩
  have hψ : PTree (sub (ext e' fun a => V (w a.1)) Q') fun x => sub (ext e fun a => V (w a)) Q (ψ x) :=
    drop.pull _ ptree_sub
  let small' (x : {x // Q' x}) : Unif.Tree := .node (small (ψ x)) (Coded.enc x.1.1.2)
  have ht' : PTime (ext e' fun a => V (w a.1)) fun x => x.1.2 := ht.weaken
  have le' : PTree (sub (ext e' fun a => V (w a.1)) Q') small' := PTree.node (le.pull ψ hψ) ht'.restrict
  have less : PTree small' fun x => small (ψ x) := PTree.self.fst
  have hs : PTime small' fun x => x.1.1.2 := PTree.self.snd
  -- O₁ is the obfuscator of Theorem 14.3, for the strings that pass the test.
  obtain ⟨Z₀, ⟨k₀, hk₀⟩, obf⟩ :=
    obfuscation_of_biased_tables le' (tables.pull ψ hψ) (rows.pull ψ less) (cols.pull ψ less) (step.pull ψ less)
      (hp.pull ψ less) (hJ.pull ψ less) hs.fst hs.snd
  have budget : PTime (sub (ext e' fun a => V (w a.1)) Q') fun x => 2 ^ n x.1.1.1 := (hn.pull _ first).weaken.restrict
  obtain ⟨Y, Z, ⟨i, hi⟩, ⟨k₁, hk₁⟩, ω₁, ρ₁, c₁, O₁, hO₁, system⟩ := obf (m := fun x => k * k₀ * n x.1.1.1 + 1)
    ((PTime.const (k * k₀)).mulNat (scale.pull ψ less)).succ
    (((budget.two_pow_mul (k * k₀)).pbound.mul (.const 2)).of_le fun x => (pow_succ ..).le)
  -- O₂ extends it to all strings, and O₃ reads the string as a part of its common random string.
  obtain ⟨ω₂, ρ₂, c₂, O₂, hO₂, extended⟩ := UPub.exists_extend hQ' ht'.fst ht'.snd hO₁
  obtain ⟨ω₃, ρ₃, c₃, O₃, hO₃, drawn⟩ := UPub.exists_draw (.cube (hw.pull _ first)) ht.fst ht.snd hO₂
  refine ⟨i + k * k₁, ω₃, ρ₃, c₃, O₃, hO₃, fun a ℓ S S' ε rare room all => ?_⟩
  -- It suffices to treat each string y that passes the test.
  refine drawn a _ _ _ _ (by positivity) (le_trans (Law.pr_mono _ fun y => mt fun pass => ?_) rare)
  obtain ⟨big, few, correct, point, cells, secure, safe⟩ := all y pass
  -- The loss Z of the reduction is 2^O(n).
  have pair : (Coded.enc a.2).size = 2 * a.2.1 + 2 * a.2.2 + 3 := by
    show (Coded.enc a.2.1).size + (Coded.enc a.2.2).size + 1 = _
    rw [size_enc_nat, size_enc_nat]
    omega
  have size : (sub (ext e' fun a => V (w a.1)) Q' ⟨⟨a, y⟩, pass⟩).size + 1 ≤ 2 ^ (k * n a.1) := by
    refine le_trans (le_of_eq ?_) big
    simp only [sub, ext, e', Tree.size, pair]
    omega
  have size' : (small' ⟨⟨a, y⟩, pass⟩).size + 1 = (small ⟨⟨a.1, y⟩, pass⟩).size + (2 * a.2.1 + 2 * a.2.2 + 5) := by
    simp only [small', ψ, Tree.size, pair]
    omega
  have bound {x j : ℕ} (h : x ≤ ((sub (ext e' fun a => V (w a.1)) Q' ⟨⟨a, y⟩, pass⟩).size + 1) ^ j) :
      x ≤ 2 ^ (k * j * n a.1) :=
    h.trans ((Nat.pow_le_pow_left size j).trans (le_of_eq (by rw [← pow_mul, mul_right_comm])))
  have hZ : Z ⟨⟨a, y⟩, pass⟩ ≤ 2 ^ ((i + k * k₁) * n a.1) :=
    (bound (hk₁ ⟨⟨a, y⟩, pass⟩)).trans (pow (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  -- The encoding saves enough for Theorem 14.3.
  have factor : Y ⟨⟨a, y⟩, pass⟩ ≤ 2 ^ ℓ := by
    refine (hi _).trans (le_trans ?_ few)
    rw [size']
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)
  have fine := system ⟨⟨a, y⟩, pass⟩ (Nat.two_pow_pos _) (by simpa using correct) point
    ((bound (hk₀ _)).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
    (le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ factor) cells) S S' _ secure safe
    ((Nat.mul_le_mul_left _ hZ).trans room)
  exact extended ⟨a, y⟩ pass _ _ _ (fine.mono le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hZ) safe.nonneg) (by positivity)) le_rfl)

end Pke.GeneralProof
