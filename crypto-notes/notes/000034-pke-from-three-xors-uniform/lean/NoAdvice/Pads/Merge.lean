import NoAdvice.Pads.MergeFormulas
import NoAdvice.Pads.Referee

/-! # Computing the digest

The pointers are merged along a tree with a constant number of levels, and each level is computed from a referee. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Halving Unif Finset Filter

/-- The monomials of those degrees up to which there are at most R monomials. -/
def smallSets (f R : ℕ) : Finset (Finset (Fin f)) := {E | #(univ.filter fun E' : Finset (Fin f) => #E' ≤ #E) ≤ R}

theorem card_smallSets (f R : ℕ) : Fintype.card (smallSets f R) ≤ R := by
  rw [Fintype.card_coe]
  rcases (smallSets f R).eq_empty_or_nonempty with empty | nonempty
  · simp [empty]
  obtain ⟨E, mem, largest⟩ := exists_max_image _ card nonempty
  exact (card_le_card fun E' mem' => mem_filter.2 ⟨mem_univ _, largest E' mem'⟩).trans (mem_filter.1 mem).2

theorem mem_smallSets {f R ρ : ℕ} (few : #(univ.filter fun E : Finset (Fin f) => #E ≤ ρ) ≤ R) (E : Finset (Fin f))
    (le : #E ≤ ρ) : E ∈ smallSets f R :=
  mem_filter.2 ⟨mem_univ _, (card_le_card (monotone_filter_right _ fun _ _ h => le_trans h le)).trans few⟩

variable {α : Type} {e : α → Unif.Tree} {lam lam' f m m' R N : α → ℕ}

theorem LogSize.smallSets (hf : LogSize e f) (hR : PTime e R) : Listed e fun a => smallSets (f a) (R a) := by
  have := (Listed.fin hf.ptime).finset (by simpa using hf.pbound)
  exact .coeFinset (by unfold NoAdvice.smallSets; ptime)

/-- A computed digest of m bits serves the pointers A, of lam bits each, with the blocks T, of f bits each. -/
def Merges (e : α → Unif.Tree) (A T : Type) [Coded A] [Fintype A] [Coded T] [Fintype T] (lam f m : α → ℕ)
    (C D : α → Type) [∀ a, Coded (C a)] [∀ a, Fintype (C a)] [∀ a, Coded (D a)] [∀ a, Fintype (D a)] : Prop :=
  ∃ (ζ : ∀ a, (A → V (lam a)) → (T → V (f a)) → V (m a)) (c : ∀ a, C a → (A → V (lam a)) → (T → V (f a)) → F2)
    (d : ∀ a, T → D a → V (f a) → F2), PTime e ζ ∧ PTime e c ∧ PTime e d ∧ ∀ a, IsMerge (ζ a) (c a) (d a)

/-- A referee merges 2^j pointers. -/
theorem Referee.merges {k U : ℕ} (h : Referee e k U lam f R) (j : ℕ) (hlam : LogSize e lam) (hf : LogSize e f)
    (hR : PTime e R) : Merges e (V j) (V j × Fin k) lam f (fun a => lam a * (U * (1 + k * (j + 1))))
      (fun a => V j × smallSets (lam a) (R a)) fun a => smallSets (f a) (R a) := by
  obtain ⟨l, B, B', hl, hB, hB', referee⟩ := h
  obtain ⟨co, merge⟩ := exists_level_merge j
  have ⟨_, _, _, _⟩ := hlam
  have ⟨_, _, _, _⟩ := hf
  have := hlam.cube.piConst (V j)
  have := hf.cube.piConst (V j × Fin k)
  have := hlam.smallSets hR
  have := hf.smallSets hR
  have size (a) : Fintype.card (Fin (l a) ⊕ Fin k × Option (Fin j) × Fin (lam a * U)) ≤
      lam a * (U * (1 + k * (j + 1))) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right (referee a).1 _).trans_eq (by ring)
  obtain ⟨put, get, hput, -, back⟩ :=
    (Listed.tables (I := F2) (by ptime) ((hlam.mul_const _).pbound.two_pow_of_le size)).exists_retraction
      (hlam.mul_const (U * (1 + k * (j + 1)))).cube fun a => by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] using
        Nat.pow_le_pow_right two_pos (size a)
  refine ⟨_, _, _, ?_, ?_, ?_, fun a => (merge (referee a).2.choose_spec.1 _ _
    (mem_smallSets (referee a).2.choose_spec.2.1) (mem_smallSets (referee a).2.choose_spec.2.2)).pad (fun p => p)
    (put a) (fun i => ⟨i, id, fun _ => rfl⟩) (get a) (back a)⟩
  · obtain ⟨C, eq⟩ : ∃ C : ∀ a, V (lam a) → (Fin k × Fin (f a) → F2) → V (l a), ∀ a x y, B a x y = C a x y :=
      ⟨fun a x y => B a x y, fun _ _ _ => rfl⟩
    obtain ⟨C', eq'⟩ :
        ∃ C : ∀ a, V (f a) → (Fin (lam a) ⊕ Fin (l a) → F2) → V (lam a * U), ∀ a x y, B' a x y = C a x y :=
      ⟨fun a x y => B' a x y, fun _ _ _ => rfl⟩
    simp only [eq, eq', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hB hB' ⊢
    ptime
  · unfold monom
    ptime
  · unfold monom
    ptime

/-- A tree of i levels merges 2^(ji) pointers. Each level multiplies the length by X. -/
theorem merges_levels {k U X : ℕ} (j : ℕ) (hX : X = U * (1 + k * (j + 1))) (pos : 0 < X) {lo : α → ℕ} (hf : LogSize e f)
    (hR : PTime e R) (referee : ∀ lam : α → ℕ, PTime e lam → (∀ a, lo a ≤ lam a ∧ lam a ≤ N a) → Referee e k U lam f R)
    (i : ℕ) (hlam : LogSize e lam) (range : ∀ a, lo a ≤ lam a ∧ lam a * X ^ i = N a) :
    ∃ (A T : Type) (_ : Coded A) (_ : Fintype A) (_ : Coded T) (_ : Fintype T) (C : IndexSets α),
      Fintype.card A = 2 ^ (j * i) ∧ Fintype.card T = i * (2 ^ j * k) ∧
      (∀ a, Fintype.card (C.T a) ≤ (2 ^ (j * i) * R a) ^ i) ∧
      Merges e A T lam f N C.T fun a => smallSets (f a) (R a) := by
  have := hf.cube
  have := hf.smallSets hR
  induction i generalizing lam with
  | zero =>
    obtain rfl : lam = N := funext fun a => by simpa using (range a).2
    have := hlam.cube.piConst Unit
    have := hf.cube.piConst (Fin 0)
    exact ⟨Unit, Fin 0, inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun _ => Unit⟩, by simp, by simp,
      by simp, fun _ p _ => p (), fun _ _ _ _ => 1, fun _ _ _ _ => 0, by ptime, by dsimp only; ptime, by ptime,
      fun _ _ Φ => ⟨fun _ => Φ, fun _ _ _ _ => 0, fun _ _ _ _ _ _ => rfl, by simp⟩⟩
  | succ i ih =>
    obtain ⟨ζ, c, d, hζ, hc, hd, first⟩ := (referee lam hlam.ptime fun a =>
      ⟨(range a).1, (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)).trans (range a).2.le⟩).merges j hlam hf hR
    subst hX
    obtain ⟨A, T, _, _, _, _, C, cardA, cardT, cardC, ζ', c', d', hζ', hc', hd', rest⟩ :=
      ih (hlam.mul_const (U * (1 + k * (j + 1)))) fun a =>
        ⟨(range a).1.trans (Nat.le_mul_of_pos_right _ pos), by rw [← (range a).2]; ring⟩
    have := hc'.listed
    have := hlam.smallSets hR
    have := hlam.cube.piConst (A × V j)
    have := hf.cube.piConst (V j × Fin k ⊕ T)
    have words : Fintype.card (V j) = 2 ^ j := by simp
    refine ⟨A × V j, V j × Fin k ⊕ T, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨fun a => A × (V j × smallSets (lam a) (R a)) × C.T a⟩, ?_, ?_, fun a => ?_, _, _, _, ?_, ?_, ?_,
      fun a => (first a).comp (rest a)⟩
    · rw [Fintype.card_prod, cardA, words]
      ring
    · rw [Fintype.card_sum, Fintype.card_prod, cardT, words, Fintype.card_fin]
      ring
    · have more : 2 ^ (j * i) * R a ≤ 2 ^ (j * (i + 1)) * R a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ i.le_succ))
      dsimp only
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, cardA, words]
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_smallSets ..))
        ((cardC a).trans (Nat.pow_le_pow_left more i)))).trans_eq ?_
      rw [pow_succ (2 ^ (j * (i + 1)) * R a) i]
      ring
    · ptime
    · dsimp only
      ptime
    · exact hd.sumElimTable hd'

/-- Tilings give a digest of τ f bits for K pointers of f bits, with T blocks and 2^(f/2^l) coefficients. -/
def GivesMerges (K T τ l : ℕ) : Prop := ∃ f₀ p h C, ∀ {α : Type} {e : α → Unif.Tree} {f top : α → ℕ},
  HasTilings e p h top → LogSize e f → (∀ a, f₀ ≤ f a ∧ f a * C ≤ top a) →
  Merges e (Fin K) (Fin T) f f (fun a => f a * τ) (fun a => Fin (2 ^ (f a / 2 ^ l))) fun a => Fin (2 ^ (f a / 2 ^ l))

theorem GivesReferees.givesMerges {k U j i r l K τ : ℕ} (h : GivesReferees k U r (2 * l)) (k_pos : 0 < k)
    (U_pos : 0 < U) (r_pos : 0 < r) (i_pos : 0 < i) (hτ : τ = r * k * (U * (1 + k * (j + 1))) ^ i)
    (small : 2 * i * τ ≤ 2 ^ l) (K_pos : 0 < K) (few : K ≤ 2 ^ (j * i)) : GivesMerges K (i * (2 ^ j * k)) τ l := by
  obtain ⟨lo, p, h, referees⟩ := h
  refine ⟨lo + 2 * (j * i * i) * 2 ^ l, p, h, τ * U, fun {α e f top} tilings hf range => ?_⟩
  have longer (a) : f a ≤ r * (k * f a) := (Nat.le_mul_of_pos_left _ k_pos).trans (Nat.le_mul_of_pos_left _ r_pos)
  have hlam := (hf.const_mul k).const_mul r
  have hR := ((hf.mul_const τ).div_const (2 ^ (2 * l))).two_pow
  obtain ⟨A, T, _, _, _, _, C, cardA, cardT, cardC, ζ, c, d, hζ, hc, hd, merge⟩ :=
    merges_levels (k := k) (U := U) (lo := fun a => r * (k * f a)) (N := fun a => f a * τ) j rfl
      (Nat.mul_pos U_pos (by omega)) hf hR (fun lam hlam between => by
      obtain ⟨m, B, B', hm, hB, hB', referee⟩ := referees tilings hf.ptime hlam fun a =>
        ⟨(((Nat.le_add_right ..).trans (range a).1).trans (longer a)).trans (between a).1, (between a).1,
          ((Nat.mul_le_mul_right U (between a).2).trans (mul_assoc ..).le).trans (range a).2⟩
      refine ⟨m, B, B', hm, hB, hB', fun a => ?_⟩
      obtain ⟨short, ρ, ok, few, few'⟩ := referee a
      have le := Nat.pow_le_pow_right two_pos (Nat.div_le_div_right (c := 2 ^ (2 * l)) (between a).2)
      exact ⟨short, ρ, ok, few.trans le, few'.trans le⟩) i hlam fun a => ⟨le_rfl, by rw [hτ]; ring⟩
  have exponent (a) : 2 * i * (f a * τ / 2 ^ (2 * l)) ≤ f a / 2 ^ l := by
    refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos l)).2 (Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos l))
    calc _ = 2 * i * (f a * τ / 2 ^ (2 * l) * 2 ^ (2 * l)) := by generalize f a * τ / _ = x; ring
      _ ≤ 2 * i * (f a * τ) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = f a * (2 * i * τ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have coefficients := Listed.fin (hf.div_const (2 ^ l)).two_pow
  have hC := hc.listed
  have hD := hf.smallSets hR
  obtain ⟨u, hu⟩ := hC.exists_embedding coefficients fun a => by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine (cardC a).trans ?_
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos l)).2 ((Nat.le_add_left ..).trans (range a).1)
    have := exponent a
    rw [mul_assoc, mul_comm i] at this
    rw [← pow_add, ← pow_mul, add_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨v, hv⟩ := hD.exists_embedding coefficients fun a => by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (card_smallSets ..).trans
      (Nat.pow_le_pow_right two_pos ((Nat.le_mul_of_pos_left _ (by omega)).trans (exponent a)))
  obtain ⟨put, get, hput, -, back⟩ := hf.cube.exists_retraction hlam.cube fun a => by
    simpa using Nat.pow_le_pow_right two_pos (longer a)
  have : Nonempty (Fin K) := ⟨⟨0, K_pos⟩⟩
  obtain ⟨slot⟩ : Nonempty (Fin K ↪ A) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, cardA])
  obtain ⟨pointer, inverse⟩ : ∃ π : A → Fin K, ∀ x, π (slot x) = x := ⟨_, Function.leftInverse_invFun slot.injective⟩
  have name := Fintype.equivFinOfCardEq cardT
  have := hf.cube
  have := hf.cube.piConst (Fin K)
  have := hf.cube.piConst (Fin (i * (2 ^ j * k)))
  refine ⟨_, _, _, ?_, ?_, ?_, fun a => (((merge a).pad (fun p x => put a (p (pointer x))) (fun v => v)
    (fun x => ⟨slot x, get a, fun p => by simp only [back, inverse]⟩) id fun _ => rfl).extend (u a) (v a)).rename name⟩
  all_goals
    have := ptime_inv hu coefficients
    have := ptime_inv hv coefficients
    try simp only [extend_eq_inv]
    ptime

/-- **The digests of Lemma 10.5.** Given tilings, digests are computed, with the constants of Three XORs. -/
theorem eventually_merges : ∀ᶠ w : ℕ in atTop, ∃ T τ, 0 < T ∧ T ≤ 2 ^ 2 ^ (6 * w + 1) ∧
    τ ≤ 2 ^ (23 * w * 2 ^ (22 * w)) ∧ ∀ K, 0 < K → K ≤ 2 ^ 2 ^ (23 * w) → GivesMerges K T τ (2 ^ (23 * w)) := by
  have large : ∀ᶠ w : ℕ in atTop, 64 * w ≤ 2 ^ w := by growth
  filter_upwards [eventually_referees, large, eventually_ge_atTop 2] with w
    ⟨k, U, k_pos, U_pos, size, referees⟩ large two
  obtain ⟨blocks, digest, small⟩ := Mg.nums two large k_pos U_pos size
  refine ⟨_, _, Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) k_pos), blocks, digest,
    fun K pos few => referees.givesMerges k_pos U_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _) rfl
      ((Nat.mul_le_mul_left _ digest).trans small) pos (few.trans_eq ?_)⟩
  rw [← pow_add, ← add_mul]

end NoAdvice
