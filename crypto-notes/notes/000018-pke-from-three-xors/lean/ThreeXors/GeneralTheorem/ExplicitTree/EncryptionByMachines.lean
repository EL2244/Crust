import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.GeneralTheorem.ExplicitTree.OneMachinePerFamily
import ThreeXors.PublicKeys.Encryption.PublishingRandomString

/-! # Encryption by machines, on strings of one length

The schemes are padded to the length 2^(a n) (Lemma 29.2(a)), and each of their three maps is run by one machine. This
is the form of Theorem 29.11(a). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

variable {ι : Type} {Ok : ι → Prop} {args : ι → List ℕ} {n m : ι → ℕ} {H : ι → ℕ → Prop} {k : ℕ}

/-- A number that is polynomial in the code of an index is at most 2^(a n) for every large a. -/
theorem exists_le_two_pow_of_pbound (small : ∀ i, Ok i → 0 < n i ∧ (args i).length = k ∧ ∀ x ∈ args i, x ≤ 2 ^ n i)
    {f : {i // Ok i} → ℕ} (h : PBound (inp Ok args n) f) : ∃ c, ∀ a ≥ c, ∀ i, f i ≤ 2 ^ (a * n i.1) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(k + 4) * c, fun a ha i => (hc i).trans ?_⟩
  obtain ⟨pos, len, le⟩ := small i.1 i.2
  have a₁ := size_enc_list_le (l := args i.1) (k := 2 * 2 ^ n i.1 + 1) fun x hx => by
    have := le x hx; rw [size_enc_nat]; omega
  have a₂ : (inp Ok args n i).size = (Coded.enc (args i.1)).size + (Coded.enc (2 ^ n i.1)).size + 1 := rfl
  have a₃ : (inp Ok args n i).size + 1 ≤ 2 ^ k * (8 * 2 ^ n i.1) := by
    have := Nat.two_pow_pos (n i.1)
    have b := Nat.mul_le_mul_left k (show 2 * 2 ^ n i.1 + 1 + 1 ≤ 8 * 2 ^ n i.1 by omega)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show k + 1 ≤ 2 ^ k from k.lt_two_pow_self))
    rw [len] at a₁
    rw [a₂, size_enc_nat, add_mul]
    omega
  rw [show 8 = 2 ^ 3 from rfl, ← pow_add, ← pow_add] at a₃
  refine (pow_le_pow_mul a₃ c).trans (Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.mul_le_mul_right _ ha)))
  rw [mul_right_comm]
  have : k ≤ k * n i.1 := Nat.le_mul_of_pos_right _ pos
  exact Nat.mul_le_mul_right _ (by rw [add_mul]; omega)

/-- A family on the indices that satisfy `Ok` extends to all indices. -/
theorem exists_extension_to_all_indices {β : ι → Type} (d : ∀ i, β i) (f : ∀ i : {i // Ok i}, β i.1) :
    ∃ g : ∀ i, β i, (fun i : {i // Ok i} => g i.1) = f := by
  classical
  exact ⟨fun i => if h : Ok i then f ⟨i, h⟩ else d i, funext fun i => dite_eq_left i.2⟩

/-- Four strings of length 2^(a n) are not longer than one for n + 1. So the length of an argument determines n. -/
theorem four_le {a n : ℕ} (h : 2 ≤ a) : 4 * 2 ^ (a * n) ≤ 2 ^ (a * (n + 1)) := by
  rw [mul_add, pow_add, mul_comm, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)

/-- One bit encryption scheme, regarded as a scheme on strings that ignores the security parameter. -/
def constantStringEncryption {B : ℕ} (E : Cca.System (V B) (V B) (V B) F2 (V B)) : Notions.StringEncryption 1 :=
  Cca.onStrings (fun _ => E) (fun _ => .refl _) (fun _ => .refl _) (fun _ => .refl _)
    (fun _ => (Equiv.funUnique (Fin 1) F2).symm) fun _ => .refl _

/-- For every large a, the padded schemes run on machines and have the same fraction of correct keys. The padding costs
(a + 4) n in the level. -/
theorem encryption_by_machines (small : ∀ i, Ok i → 0 < n i ∧ (args i).length = k ∧ ∀ x ∈ args i, x ≤ 2 ^ n i)
    (h : EncI (inp Ok args n) (fun i => m i.1) fun i => H i.1) :
    ∃ c, ∀ a ≥ c, Generic.Encrypts Ok args a n m fun i β => H i (β + (a + 4) * n i) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨ω, κ, r, c, E, time, good⟩ := h
  -- Pad all lengths to 2^(a n).
  obtain ⟨a₁, le⟩ :=
    exists_le_two_pow_of_pbound small (((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).pbound
  refine ⟨a₁ + 2, fun a ha => ?_⟩
  have hB : PTime (inp Ok args n) fun i => 2 ^ (a * n i.1) :=
    (show PTime (inp Ok args n) fun i => 2 ^ n i.1 from PTree.self.snd).two_pow_mul a
  obtain ⟨E', time', pad⟩ := time.exists_pad hB (le a (by omega))
  obtain ⟨F, rfl⟩ := exists_extension_to_all_indices
    (β := fun i => Cca.System (V (2 ^ (a * n i))) (V (2 ^ (a * n i))) (V (2 ^ (a * n i))) F2 (V (2 ^ (a * n i))))
    (fun _ => ⟨0, 0, 0⟩) E'
  obtain ⟨-, -, -, -, key, encrypt, decrypt⟩ := time'
  have four (i) := four_le (a := a) (n := n i) (by omega)
  have pos (i) := Nat.two_pow_pos (a * n i)
  have right' (i ok) : (F i).Correct (lv (2 ^ m i)) := (pad ⟨i, ok⟩).1 _ (good ⟨i, ok⟩).1
  -- The argument of each of the three maps is long enough to determine n.
  refine ⟨fun i => ThreeXors.Bridge.scheme (constantStringEncryption (F i)) 0,
    runs_of_ptime (a := fun i => 2 ^ (a * n i)) (a₀ := a) (by omega) small
      (fun i _ => by have := four i; have := pos i; omega) hB key,
    runs_of_ptime (a := fun i => 2 ^ (a * n i) + 1 + 2 ^ (a * n i)) (a₀ := a) (by omega) small
      (fun i _ => by have := four i; have := pos i; omega) hB ?_,
    runs_of_ptime (a := fun i => 2 ^ (a * n i) + 2 ^ (a * n i)) (b := fun _ => 1 + 1) (a₀ := a) (by omega) small
      (fun i _ => by have := four i; have := pos i; omega) (.const _) ?_,
    fun i ok => ⟨fun b hb => ?_, ?_, fun β hβ hyp => ?_⟩⟩
  -- Encryption and decryption split their arguments in polynomial time.
  · change PTime (ext (inp Ok args n) fun i => V (2 ^ (a * n i.1) + 1 + 2 ^ (a * n i.1))) fun p =>
      (F p.1.1).enc (left (left p.2)) (right (left p.2) 0) (right p.2)
    ptime
  · change PTime (ext (inp Ok args n) fun i => V (2 ^ (a * n i.1) + 2 ^ (a * n i.1))) fun p =>
      Fin.append (fun _ : Fin 1 => ((F p.1.1).dec (left p.2) (right p.2)).1)
        fun _ : Fin 1 => ((F p.1.1).dec (left p.2) (right p.2)).2
    ptime
  -- The lengths.
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  -- Correctness.
  · have := le_of_eq_of_le
      (ThreeXors.Bridge.prob_eq (Ω := Notions.Bits (Fin (2 ^ (a * n i)))) (ThreeXors.full_bits _) _).symm
      (Cca.onStrings_correct (fun _ => F i) (fun _ => .refl _) (fun _ => .refl _) (fun _ => .refl _)
        (fun _ => (Equiv.funUnique (Fin 1) F2).symm) (fun _ => .refl _) (t := 0) (right' i ok))
    unfold ThreeXors.Scheme.ct
    rw [ThreeXors.Bridge.append_fun]
    exact this
  -- Security. Each of the two terms of the advantage is at most half of 2^-β.
  · have np := (small i ok).1
    have e : (a + 4) * n i = a * n i + 4 * n i := add_mul ..
    have room : (2 ^ β + 1) * (4 * 2 ^ (a * n i) + 4) ≤ 2 ^ (β + (a + 4) * n i) := by
      have := Nat.two_pow_pos β
      have := pos i
      refine (Nat.mul_le_mul (show _ ≤ 2 ^ (β + 1) by rw [pow_succ]; omega)
        (show _ ≤ 2 ^ (a * n i + 3) by rw [pow_add]; omega)).trans ?_
      rw [← pow_add]
      exact pow (by omega)
    have adv : lv (β + (a + 4) * n i) + lv (2 ^ m i + 1) ≤ lv β :=
      (add_le_add (lv_le (show β + 1 ≤ _ by omega)) (lv_le (show β + 1 ≤ _ by omega))).trans
        (NoisyTools.err_add_err β).le
    exact ThreeXors.Bridge.cca _ 0 _ ⟨Cca.onStrings_correct _ _ _ _ _ _ ((right' i ok).trans (lv_le hβ)),
      Cca.onStrings_secure _ _ _ _ _ _ (.refl _) ⟨IsProj.pi fun _ => .id, IsProj.apply _, by simp⟩ (.refl _)
        fun σ _ A₁ A₂ h₁ h₂ => ((pad ⟨i, ok⟩).2 _ _ _ ((good ⟨i, ok⟩).2 _ hyp) room σ A₁ A₂ h₁ h₂).trans adv⟩

end Pke.GeneralProof
