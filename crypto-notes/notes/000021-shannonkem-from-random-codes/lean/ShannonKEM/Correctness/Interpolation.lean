import ShannonKEM.Correctness.Decoder
import ShannonKEM.Correctness.Noise
import ShannonKEM.Specification.Fields.SlotCode
import ShannonKEM.Statements.Classical
/-!
# The specified decoder is admissible

It always has a candidate, because the pattern of the best symbols in the first blocks is allowed
and can be interpolated. A message is the same as its two polynomials.
-/
noncomputable section
namespace ShannonKEM.KEM.Correctness
open Classical
open ReedSolomon (Level Symbol symbolRank reliability)
variable {n : ℕ} {L : Level} {P : Params}

theorem card_first (h : L.k ≤ n) : (Finset.univ.filter fun i : Fin n => i.1 < L.k).card = L.k := by
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- Some polynomial takes given values in the first `k` blocks, since no two take the same. -/
theorem interpolation (field : ReedSolomon.Whole L.h L.poly) (points : L.Apart n) (h : L.k ≤ n)
    (v : Fin n → Symbol L.h) : ∃ c, ∀ i : Fin n, i.1 < L.k → L.codeword c i = v i := by
  have inj : Function.Injective fun c (i : Fin L.k) => L.codeword c (Fin.castLE h i) :=
      fun c c' same => by
    have zero := ReedSolomon.roots field points (fun j => c j + c' j) (·.1 < L.k)
      ((card_filter_eq_card_subtype _).symm.trans (card_first h)).ge fun i hi => by
        rw [ReedSolomon.ev_add]
        exact (congrArg (· + _) (congrFun same ⟨i, hi⟩)).trans (ZModModule.add_self _)
    exact funext fun j => sub_eq_zero.1 ((ZModModule.sub_eq_add _ _).trans (congrFun zero j))
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj fun i => v (Fin.castLE h i)
  exact ⟨c, fun i hi => congrFun hc ⟨i, hi⟩⟩

theorem exists_minimizer {α : Type} [Fintype α] {p : α → Prop} (f : α → ℕ) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
  simpa using Finset.exists_min_image (Finset.univ.filter p) f
    (h.imp fun a => by simp)

theorem exists_best {h : ℕ} (s : Symbol h → ℕ) (pad : Symbol h) : ∃ a, symbolRank s pad a = 0 := by
  obtain ⟨a, ⟨-, least⟩, first⟩ := exists_minimizer (fun a => ReedSolomon.val (a + pad))
    (exists_minimizer (p := fun _ => True) s ⟨0, trivial⟩)
  refine ⟨a, Finset.card_eq_zero.2 (Finset.filter_false_of_mem ?_)⟩
  rintro b - (lower | ⟨tie, earlier⟩)
  · exact absurd (least b trivial) (by omega)
  · exact absurd (first b ⟨trivial, tie ▸ least⟩) (Nat.not_le.2 earlier)

theorem exists_sorted (S : Fin n → ℕ) : ∃ place : Fin n ↪ ℕ, ∀ i j, place i < place j → S j ≤
    S i := by
  refine ⟨⟨fun i => (Finset.univ.sup S - S i) * n + i, fun i j h => Fin.ext ?_⟩,
    fun i j before => ?_⟩
  · simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] using
      congrArg (· % n) h
  · by_contra more
    have top : S j ≤ Finset.univ.sup S := Finset.le_sup (Finset.mem_univ j)
    have :=
      Nat.mul_le_mul_right n (show Finset.univ.sup S - S j + 1 ≤ Finset.univ.sup S - S i by omega)
    have before : (Finset.univ.sup S - S i) * n + i < (Finset.univ.sup S - S j) * n + j := before
    rw [Nat.succ_mul] at this
    omega

theorem exists_chosen (field : ReedSolomon.Whole L.h L.poly) (points : L.Apart n) (h : L.k ≤ n)
    (s : Fin n → Symbol L.h → ℕ) (pad) : ∃ c, L.Chooses s pad c := by
  obtain ⟨place, sorted⟩ := exists_sorted fun i => reliability L.theta (s i)
  choose best isBest using fun i => exists_best (s i) (pad i)
  obtain ⟨c, hc⟩ := interpolation field points h best
  refine (exists_minimizer _ ?_).imp fun _ nearest => ⟨place, sorted, nearest⟩
  refine ⟨c, fun i => if i.1 < L.k then some 0 else none, ⟨?_, .inl ?_⟩, fun i r => ?_⟩
  · exact (congrArg Finset.card (Finset.filter_congr fun i _ => by simp)).trans (card_first h)
  · exact Finset.card_eq_zero.2
      (Finset.filter_false_of_mem fun i _ => by by_cases hi : i.1 < L.k <;> simp [hi])
  · by_cases hi : i.1 < L.k <;> simp [hi, hc, isBest]

/-- The two polynomials can be any, and they determine the message. -/
theorem polynomials_bijective (C : Slots.MessageCode) {m : ℕ}
    (hm : m = C.first.h * C.first.k + C.second.h * C.second.k) :
    Function.Bijective fun μ : Bits (Fin m) => (C.firstPolynomial μ, C.secondPolynomial μ) := by
  have inside {h k : ℕ} (j : Fin k) (x : Fin h) : h * j + x < h * k :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.2 _) (Nat.mul_le_mul_left h j.2)
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun (c, c') => ?_, ?_⟩
  · refine ⟨slice (fun p => if p < C.first.h * C.first.k then flat c p
      else flat c' (p - C.first.h * C.first.k)) 0, Prod.ext ?_ ?_⟩ <;> funext j x <;>
      have := inside j x <;> refine (Params.bitAt_slice _ _ (by omega)).trans ?_
    · rw [Nat.zero_add, Nat.zero_add, ite_eq_left this, Nat.mul_comm, flat_entry]
    · rw [Nat.zero_add, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.mul_comm, flat_entry]
  · simp [hm, Nat.pow_add, Nat.pow_mul]

/-- Both polynomials have two blocks to spare, and together they fill the message. -/
abbrev CodeFits (P : Params) : Prop :=
  P.code.first.k + 2 ≤ P.code.n ∧ P.code.second.k + 2 ≤ P.code.n ∧
  P.m = P.code.first.h * P.code.first.k + P.code.second.h * P.code.second.k

theorem decoderIsAdmissible (fields : P.code.Fit) (fits : CodeFits P) : P.DecoderIsAdmissible := by
  obtain ⟨-, ⟨points₁, points₂⟩, field₁, field₂, -⟩ := fields
  obtain ⟨room₁, room₂, length⟩ := fits
  have message := polynomials_bijective P.code length
  refine fun W T y => ⟨?_, fun μ μ' decodable decoded => ?_⟩
  · have pair {p : _ → Prop} {q : _ → _ → Prop} (first : ∃ c, p c) (second : ∀ c, ∃ c', q c c') :
        ∃ μ : Bits (Fin P.m), p (P.code.firstPolynomial μ) ∧
          q (P.code.firstPolynomial μ) (P.code.secondPolynomial μ) := by
      obtain ⟨c, hc⟩ := first
      obtain ⟨c', hc'⟩ := second c
      obtain ⟨μ, hμ⟩ := message.2 (c, c')
      cases hμ
      exact ⟨μ, hc, hc'⟩
    exact pair (exists_chosen field₁ points₁ (by omega) _ _) fun c =>
      exists_chosen field₂ points₂ (by omega) (fun i e => max P.code.second.lo
        (min P.code.second.clip (P.code.distance W T y i (P.code.first.codeword c i) e)))
        fun i x => P.code.blockStream W i x
  · have first := eq_of_wins room₁ decodable.1 decoded.1
    have second := decoded.2
    rw [first] at second
    exact message.1 (Prod.ext first (eq_of_wins room₂ decodable.2 second))

theorem hasImplementation (admissible : P.DecoderIsAdmissible) (room : 512 ≤ P.digestGates) :
    P.HasImplementation := by
  choose decode decodes using fun W T y => (admissible W T y).1
  let zeros (In Out : Type) : Circuit In Out := ⟨⟨Unit, [], fun _ => .inr ()⟩, nofun⟩
  exact ⟨⟨decode, fun W T y μ h => (admissible W T y).2 μ _ h (decodes W T y), zeros _ _, zeros _ _,
    room⟩, decodes⟩

end ShannonKEM.KEM.Correctness
