import ThreeXors.PublicKeys.KeyEncapsulation.WordsBlocksAndTags

/-! # The chain is correct

For almost every key, all encodings are read correctly and the hidden branch of Start is never taken (`Good`). The
sender then passes through the true names and tags, so the receiver finds the same session key (`kem_correct`). This is
the first of the claims on encryption in Section 14.4. -/

open scoped Classical

noncomputable section

namespace Pke.Path

variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks]

/-! ## Tags -/

/-- Two tags agree except in their last `j` blocks. After `j` steps the sender knows this much of the true tag. -/
private def Tag.AgreeBut (j : ℕ) (t t' : Tag ρ s Ks) : Prop :=
  t.2 = t'.2 ∧ ∀ l : Fin (ρ + 1), l + j ≤ ρ → t.1 l = t'.1 l

section Unmask
variable {j : ℕ} {t T : Tag ρ s Ks}

/-- Whoever still knows the first block of the current tag `T` can unmask the next block `y`. -/
private theorem Tag.AgreeBut.first_block (h : t.AgreeBut j T) (le : j ≤ ρ) (y : V s) (T' : Tag ρ s Ks) :
    (T + pack y T' + t).1 0 = y := by
  change T.1 0 + y + t.1 0 = y
  rw [h.2 0 (by simpa using le), add_add_cancel_middle]

/-- Unmasking also gives the next tag `T'`, with one more block unknown. -/
private theorem Tag.AgreeBut.unpack [Bits Ks] [LinearBits Ks] (h : t.AgreeBut j T) (y : V s) (T' : Tag ρ s Ks) :
    (unpack (T + pack y T' + t)).AgreeBut (j + 1) T' := by
  refine ⟨?_, fun l hl => ?_⟩
  · change T.2 + T'.2 + t.2 = T'.2
    rw [h.1, LinearBits.add_add_cancel_middle]
  · induction l using Fin.lastCases with
    | last => exact absurd hl (by rw [Fin.val_last]; omega)
    | cast l =>
      simp only [Path.unpack, Fin.snoc_castSucc]
      change T.1 l.succ + T'.1 l.castSucc + t.1 l.succ = _
      rw [h.2 l.succ (by rw [Fin.val_castSucc] at hl; rw [Fin.val_succ]; omega), add_add_cancel_middle]

end Unmask

/-- For most hidden strings no seed opens the hidden branch, since the flag is twice as long as a seed. -/
theorem Generators.pr_flag_eq_zero [Finite Ks] (G : Generators n ρ s Ks) :
    ((unif (Hidden n ρ s Ks)).pr fun v => ∃ w, (v + G.long w).1 = 0) ≤ 1 / 2 ^ n :=
  calc ((unif (Hidden n ρ s Ks)).pr fun v => ∃ w, (v + G.long w).1 = 0)
      ≤ (unif (Hidden n ρ s Ks)).pr fun v => ∃ w, v.1 = (G.long w).1 :=
        Law.pr_mono _ fun _ h => h.imp fun _ => LinearBits.add_eq_zero.1
    _ = (unif (V n × V n)).pr fun f => ∃ w, f = (G.long w).1 := pr_unif_fst fun f => ∃ w, f = (G.long w).1
    _ ≤ 1 / 2 ^ n := pr_mem_range_le (by simp [pow_add]) _

namespace Parts

variable {S : Parts n ρ s Ks R₀ E₀ R₁ E₁}

/-- A good key: every encoding is read correctly at every leaf, and no seed opens the hidden branch. -/
def Good (S : Parts n ρ s Ks R₀ E₀ R₁ E₁) (k : Fin (ρ + 2) → V n) (ω : Rest n ρ s Ks R₀ R₁) : Prop :=
  (∀ z, S.headBox.read (S.key k ω).1 z = S.head.value (0, k 0, ω.1) z) ∧
    (∀ i z, S.linkBox.read ((S.key k ω).2 i) z = S.link.value (S.linkRoot (k i.castSucc) (k i.succ)) z) ∧
    ∀ w, (ω.1.2.2 + S.long w).1 ≠ 0

section Walk
variable [Bits Ks] [LinearBits Ks] {k : Fin (ρ + 2) → V n} {ω : Rest n ρ s Ks R₀ R₁}

/-- With a good key, the sender arrives at the true blocks `y` and the true session key. Each step loses one block of
the tag, and there are just enough. -/
private theorem Good.walk (h : S.Good k ω) (x : V (ρ + 1)) {y : Blocks (ρ + 1) s}
    (hy : ∀ i, y i = (S.prf (k i.castSucc) (name (start s x) y i.castSucc)).2) :
    (S.walk (S.key k ω) x).1 = y ∧ (S.walk (S.key k ω) x).2.2 = (S.prf (k (Fin.last _)) y).1.2 := by
  -- After `i` steps the sender has name `i`, and its tag except for the last `i` blocks.
  have := finRange_foldl_induction (a := (start s x, S.headBox.read (S.key k ω).1 (flat (start s x))))
    (f := fun p i =>
      let v := S.linkBox.read ((S.key k ω).2 i) (flat (Fin.tail p.1)) (x i) + p.2
      (Fin.snoc (Fin.tail p.1) (v.1 0), unpack v))
    (fun i p => p.1 = name (start s x) y i ∧ p.2.AgreeBut i (S.prf (k i) (name (start s x) y i)).1) ?_ ?_
  · rw [name_last] at this
    exact ⟨this.1, this.2.1⟩
  · -- Start outputs the true first tag, since its hidden branch is closed.
    rw [name_zero, h.1, S.head_value, ite_eq_right (h.2.2 _)]
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · -- The current tag unmasks the output of Step.
    rintro i ⟨_, t⟩ ⟨rfl, ht⟩
    dsimp only
    rw [h.2.1, S.link_value, show block s (x i) = start s x i from rfl, cons_tail_name, post_name (hy i)]
    exact ⟨by rw [ht.first_block i.is_le, name_succ], ht.unpack _ _⟩

/-- With a good key, the capsule consists of the true blocks. -/
theorem Good.walk_fst (h : S.Good k ω) (x : V (ρ + 1)) (y : Blocks (ρ + 1) s) :
    (S.walk (S.key k ω) x).1 = complete (fun i => S.prf (k i)) 0 (start s x) y :=
  (h.walk x fun _ => complete_of_le (Nat.zero_le _)).1

/-- With a good key, the sender's session key is the one that the last key assigns to the capsule. -/
theorem Good.walk_snd (h : S.Good k ω) (x : V (ρ + 1)) :
    (S.walk (S.key k ω) x).2.2 = (S.prf (k (Fin.last _)) (S.walk (S.key k ω) x).1).1.2 := by
  rw [h.walk_fst x 0]
  exact (h.walk x fun _ => complete_of_le (Nat.zero_le _)).2

end Walk

variable [Finite Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] {δ : ℝ}

/-- Few keys are bad, by a union bound over the `ρ + 2` encodings and the hidden branch. -/
theorem pr_not_good (h : S.Correct δ) :
    ((unif ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁)).pr fun p => ¬S.Good p.1 p.2) ≤ (ρ + 2) * δ + 1 / 2 ^ n := by
  -- The encoding of Start errs,
  have head : ((unif ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁)).pr fun p =>
      ∃ z, S.headBox.read (S.key p.1 p.2).1 z ≠ S.head.value (0, p.1 0, p.2.1) z) ≤ δ :=
    IsPart.pr_le (get := (·.2.2.1)) (set := fun p r => (p.1, p.2.1, r, p.2.2.2)) {} fun p => h.head (0, p.1 0, p.2.1)
  -- or an encoding of Step errs,
  have link (i : Fin (ρ + 1)) : ((unif ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁)).pr fun p =>
      ∃ z, S.linkBox.read ((S.key p.1 p.2).2 i) z ≠ S.link.value (S.linkRoot (p.1 i.castSucc) (p.1 i.succ)) z) ≤ δ :=
    (isPart_update i).snd.snd.snd.pr_le fun p => by simpa only [key, Function.update_self] using h.link _
  -- or some seed opens the hidden branch.
  have flag : ((unif ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁)).pr fun p =>
      ∃ w, (p.2.1.2.2 + S.long w).1 = 0) ≤ 1 / 2 ^ n :=
    IsPart.pr_le (get := (·.2.1.2.2)) (set := fun p v => (p.1, (p.2.1.1, p.2.1.2.1, v), p.2.2)) {}
      fun _ => S.pr_flag_eq_zero
  have links := Law.pr_exists_le_card_mul_const _ link
  simp only [Good, not_and_or, not_forall, not_not]
  refine ((Law.pr_or_le _ _ _).trans (add_le_add head ((Law.pr_or_le _ _ _).trans (add_le_add links flag)))).trans_eq ?_
  rw [Fintype.card_fin]
  push_cast
  ring

variable [Bits Ks] [LinearBits Ks]

/-- For almost all keys, every capsule decapsulates to the sender's session key. -/
theorem kem_correct (h : S.Correct δ) : S.kem.Correct ((ρ + 2) * δ + 1 / 2 ^ n) :=
  (Law.pr_mono _ fun _ ⟨x, ne⟩ good => ne (Prod.ext rfl (good.walk_snd x).symm)).trans (pr_not_good h)

/-- The encapsulation is binding. Since a capsule is its own tag in the sense of `Cca.Kem`, this is just correctness. -/
theorem kem_binding (h : S.Correct δ) : S.kem.Binding ((ρ + 2) * δ + 1 / 2 ^ n) := by
  refine (Law.pr_mono _ ?_).trans (pr_not_good h)
  rintro _ ⟨x, _, rfl, -, ne⟩ good
  exact ne (good.walk_snd x).symm

end Parts

end Pke.Path
