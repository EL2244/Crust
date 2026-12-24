import CipherToDecoding.Cipher.Windows
import CipherToDecoding.Programs.Span
import Shared.Probability.Part

/-!
# The marked bits tell true pairs from false ones

Someone who knows the marked bits of the final key can run the best attack without guessing. They keep the separated
pairs and list their monomials and windows. A further pair is *accepted* if it is separated and its list lies in the
span of the others. A false pair is never accepted, since it violates a linear relation that the true pairs satisfy. A
true pair usually is, since few vectors of a long list lie outside the span of the rest.
-/

noncomputable section
namespace CipherToDecoding.SpanTest
open Complexity Fintype Matrix Submodule

/-- A random vector rarely lies outside the span of many independent copies of it. -/
theorem pr_notMem_span_le {Ω Q N : Type} [Finite Ω] [Nonempty Ω] [Fintype Q] [Fintype N] (f : Ω → N → F2) :
    ((unif (Option Q → Ω)).pr fun ω => f (ω none) ∉ span F2 (Set.range fun q => f (ω (some q)))) ≤
      card N / (card Q + 1) := by
  classical
  let new (i : Option Q) (ω : Option Q → Ω) := f (ω i) ∉ span F2 ((fun j => f (ω j)) '' {j | j ≠ i})
  have few (ω) : (Finset.univ.filter fun i => new i ω).card ≤ card N := by
    have independent : LinearIndependent F2 fun i : {i // new i ω} => f (ω i) :=
      linearIndependent_iff_notMem_span.2 fun i mem => i.2 (span_mono
        (by rintro _ ⟨j, hj, rfl⟩; exact ⟨j, fun e => hj.2 (Subtype.ext e), rfl⟩) mem)
    simpa only [card_subtype, Module.finrank_fintype_fun_eq_card] using independent.fintype_card_le_finrank
  have symmetric (i) : ((unif (Option Q → Ω)).pr fun ω => f (ω none) ∉ span F2 (Set.range fun q => f (ω (some q)))) ≤
      (unif _).pr (new i) := by
    have swaps : Function.Involutive fun (ω : Option Q → Ω) j => ω (Equiv.swap i none j) := fun ω => by simp
    rw [← pr_unif_comp (law_bijective swaps.bijective) (new i)]
    refine Law.pr_mono _ fun ω outside mem => outside ?_
    simp only [Equiv.swap_apply_left] at mem
    refine span_mono ?_ mem
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.1 fun e =>
      hj ((Equiv.swap i none).injective (e.trans (Equiv.swap_apply_left i none).symm))
    exact ⟨q, congrArg (fun j => f (ω j)) hq⟩
  have := (Finset.sum_le_sum (s := Finset.univ) fun i _ => symmetric i).trans
    ((Law.ex_card_filter _ _ new).ge.trans (Law.ex_le_const _ fun ω => Nat.cast_le.2 (few ω)))
  rw [le_div_iff₀' (by positivity)]
  simpa only [Finset.sum_const, Finset.card_univ, card_option, nsmul_eq_mul, Nat.cast_succ] using this

variable {n g ℓ : ℕ} {Q : Type} (d₁ d₂ : ℕ)

/-- The monomials of a plaintext and the windows of a ciphertext. -/
abbrev Coord (n g ℓ d₁ d₂ : ℕ) : Type := Monomial n d₁ ⊕ Windows n (g + 2 * ℓ) d₂

/-- The vector `F(P, C)` of a pair, or zero if the pair is not separated under the marked bits `x`. -/
def kept (x : Marked n g ℓ → F2) (p : Block n × Block n) : Coord n g ℓ d₁ d₂ → F2 :=
  separated x p.2 • Sum.elim (mon d₁ p.1) (win (g + 2 * ℓ) d₂ p.2)

open Classical in
/-- The bit that says whether the pair `none` is accepted, given the other pairs. -/
def accepts (x : Marked n g ℓ → F2) (pairs : Option Q → Block n × Block n) : F2 :=
  separated x (pairs none).2 *
    if kept d₁ d₂ x (pairs none) ∈ span F2 (Set.range fun q => kept d₁ d₂ x (pairs (some q))) then 1 else 0

theorem accepts_eq_one_iff (x : Marked n g ℓ → F2) (pairs : Option Q → Block n × Block n) :
    accepts d₁ d₂ x pairs = 1 ↔ separated x (pairs none).2 = 1 ∧
      kept d₁ d₂ x (pairs none) ∈ span F2 (Set.range fun q => kept d₁ d₂ x (pairs (some q))) := by
  rw [accepts, F2.mul_eq_one_iff]
  split_ifs with h <;> simp [h]

/-- **Only true pairs are accepted.** -/
theorem encrypt_eq_of_accepts (E : Cipher) (ω : E.Instance) {R₁ R₂ : ℕ} (split : R₁ + R₂ = E.rounds) (pos : 0 < g)
    {pairs : Option Q → Block E.n × Block E.n} (known : ∀ q, E.encrypt ω (pairs (some q)).1 = (pairs (some q)).2)
    (h : accepts (2 ^ R₁) (2 ^ R₂) (markedBits g ℓ (E.finalKey ω.1)) pairs = 1) :
    E.encrypt ω (pairs none).1 = (pairs none).2 := by
  obtain ⟨ψ, c, test⟩ := E.exists_pair_test ω split pos ℓ
  obtain ⟨sep, mem⟩ := (accepts_eq_one_iff _ _ _ _).1 h
  refine (test _ _ sep).2 fun i => ?_
  have form {p : Block E.n × Block E.n} (sep : separated (markedBits g ℓ (E.finalKey ω.1)) p.2 = 1) :
      kept (2 ^ R₁) (2 ^ R₂) (markedBits g ℓ (E.finalKey ω.1)) p ⬝ᵥ Sum.elim (ψ i) (c i) = 0 ↔
        mon _ p.1 ⬝ᵥ ψ i = win _ _ p.2 ⬝ᵥ c i := by
    rw [kept, sep, one_smul, sumElim_dotProduct_sumElim]
    exact LinearBits.add_eq_zero
  -- this linear form vanishes on the known pairs, and so on their span
  refine (form sep).1 <| (span_le (p := LinearMap.ker ((dotProductBilin F2 F2).flip (Sum.elim (ψ i) (c i))))).2
    (Set.range_subset_iff.2 fun q => ?_) mem
  rcases F2.eq_zero_or_one (separated (markedBits g ℓ (E.finalKey ω.1)) (pairs (some q)).2) with sep | sep
  · rw [kept, sep, zero_smul]
    exact Submodule.zero_mem _
  · exact (form sep).2 ((test _ _ sep).1 (known q) i)

/-- **A true pair is usually accepted.** -/
theorem pr_rejects_le [Fintype Q] (E : Cipher) (ω : E.Instance) (fits : 2 * ℓ ≤ E.n) :
    ((unif (Option Q → Block E.n)).pr fun P =>
      accepts d₁ d₂ (markedBits g ℓ (E.finalKey ω.1)) (fun j => (P j, E.encrypt ω (P j))) ≠ 1) ≤
      (E.n / g + 1 : ℕ) * (2 / 2 ^ ℓ) + card (Coord E.n g ℓ d₁ d₂) / (card Q + 1) := by
  simp only [Ne, accepts_eq_one_iff, not_and_or]
  refine (Law.pr_or_le _ _ _).trans (add_le_add ?_
    (pr_notMem_span_le fun P => kept d₁ d₂ (markedBits g ℓ (E.finalKey ω.1)) (P, E.encrypt ω P)))
  have uniform : (law fun P : Option Q → Block E.n => E.encrypt ω (P none)) = unif _ :=
    (law_comp (law_apply (K := fun _ : Option Q => Block E.n) none) (E.encrypt ω)).trans
      (law_bijective (E.encrypt_bijective ω))
  exact (pr_unif_comp uniform fun C => separated (markedBits g ℓ (E.finalKey ω.1)) C ≠ 1).trans_le
    (pr_not_separated _ fits)

/-! ## The test has a program -/

variable [NeZero n] {X : Type} [Bits X] {x : X → Marked n g ℓ → F2}

theorem programSize_separated {C : X → Block n} (hx : IsAffine x) (hC : IsAffine C) :
    ProgramSize (fun z => separated (x z) (C z)) (1 + (n + 1) * (1 + 2 * (1 + 3 * (1 + ℓ * 1 + 1)))) :=
  .prod ((card_fin _).trans_le (Nat.succ_le_succ (Nat.div_le_self _ _))) fun _ => .prod (card_fin _).le fun _ =>
    .add (.prod (card_fin _).le fun _ =>
      .bit ((((IsAffine.apply _).comp hC).add ((IsAffine.apply _).comp hx)).add (.const 1))) (.bit (.const 1))

theorem programSize_coord {P C : X → Block n} (hP : IsAffine P) (hC : IsAffine C) (i : Coord n g ℓ d₁ d₂) :
    ProgramSize (fun z => Sum.elim (mon d₁ (P z)) (win (g + 2 * ℓ) d₂ (C z)) i)
      (1 + n + d₂ * (1 + (g + 2 * ℓ) * 1)) := by
  rcases i with S | t
  · have few : card S.val ≤ n := (card_coe _).trans_le (S.val.card_le_univ.trans (ZMod.card n).le)
    exact ((ProgramSize.prod few fun i : S.val => .bit ((IsAffine.apply i.val).comp hP)).mono (by omega)).congr
      fun z => (Finset.prod_coe_sort S.val (P z)).symm
  · have agree (q j) : IsAffine fun z => window (g + 2 * ℓ) (C z) (t q).1 j + (t q).2 j + 1 :=
      (((IsAffine.apply ((t q).1 + (j : ℕ))).comp hC).add (.const ((t q).2 j))).add (.const 1)
    refine ((ProgramSize.prod (card_fin d₂).le fun q => .prod (card_fin (g + 2 * ℓ)).le fun j => .bit (agree q j)).mono
      (by omega)).congr fun z => ?_
    simp only [Sum.elim_inr, win, F2.prod_add_add_one]

/-- The test reads the marked bits and a list of pairs. -/
abbrev Input (n g ℓ : ℕ) (Q : Type) : Type := (Marked n g ℓ → F2) × (Option Q → Block n × Block n)

open Classical in
/-- If its dimensions are small, the test has programs of small size. -/
theorem small_programSize_accepts {Q : ℕ → Type} [∀ s, Fintype (Q s)] {n g ℓ d₁ d₂ : ℕ → ℕ} [∀ s, NeZero (n s)]
    (small_n : Small n) (small_g : Small g) (small_ℓ : Small ℓ) (small_d₂ : Small d₂)
    (small_Q : Small fun s => card (Q s)) (small_coord : Small fun s => card (Coord (n s) (g s) (ℓ s) (d₁ s) (d₂ s))) :
    ∃ size : ℕ → ℕ, (∀ s, ProgramSize (fun z : Input (n s) (g s) (ℓ s) (Q s) => accepts (d₁ s) (d₂ s) z.1 z.2) (size s))
      ∧ Small size := by
  obtain ⟨size, poly, test⟩ := programSize_mem_span
  have small_size : Small fun s => size (card (Q s) + card (Coord (n s) (g s) (ℓ s) (d₁ s) (d₂ s)) + 1) :=
    let ⟨c, le⟩ := Shared.polyBounded_iff_le_pow.1 poly
    (((small_Q.add small_coord).succ.add (.const 2)).pow c).mono fun s => le _
  have pair (s) (j) : IsAffine fun z : Input (n s) (g s) (ℓ s) (Q s) => z.2 j := (IsAffine.apply j).comp IsAffine.id.snd
  have sep (s j) := programSize_separated IsAffine.id.fst (pair s j).snd
  have vector (s j) := ProgramSize.pi le_rfl fun i =>
    (sep s j).mul (programSize_coord (g := g s) (ℓ := ℓ s) (d₁ s) (d₂ s) (pair s j).fst (pair s j).snd i)
  have all (s) :=
    (sep s none).mul ((test _ _).comp ((ProgramSize.pi le_rfl fun q => vector s (some q)).prodMk (vector s none)))
  exact ⟨_, all, by small⟩

end CipherToDecoding.SpanTest
