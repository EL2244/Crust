import Vrf.Lattice.Proof.Unique.Lucky
import Vrf.Lattice.Proof.Unique.Exceptions
import Vrf.Lattice.Proof.Bytes.Calls
/-! # Theorem 1 -/
noncomputable section
namespace Vrf.Lattice.UniqueProof
open Classical Common Common.Hop Vrf.Core Vrf.Qrom
variable {P : Params} {α : Type}

/-- The exceptions to Lemma 2, and the claims whose digits are not the true ones. -/
def untrue (hP : P.Sized) (hE : Exceptions P P.T) : Target P where
  Bad K A := Binding.Loose (decoder P K) P.q P.Δ (A 0)
  Lie K K7 b claim := digits P (centres P claim) ≠ top P (dot P b (Binding.ratio (decoder P K) J P.q P.Δ (K7.t 0) (K7.A 0)))
  share := hE
  pins K K7 _ _ y y' j tight clear odd fits h := not_not.2 (digits_of clear (decoder_range hP K y j).1 (decoder_range hP K y' j).1 odd
    (Binding.pinned 256 _ _ _ J P.q P.Δ 8 _ _ (K7.t 0) (K7.A 0) (fun y j => (decoder_range hP K y j).1) odd_dvd_J tight _
      ⟨odd, y, y', j, rfl⟩ fits) h)
theorem eval_trueOutput {g : Bytes → P.Stream} {pk : Bytes} (h : pk.length = P.offset 7) (x : Input) : eval g (trueOutput P pk x) =
    some (output (g (hashIn P pk x 2 (top P (dot P (vecAt g pk x) (Binding.ratio (decoder P (headAt g pk)) J P.q P.Δ
      ((rowsAt g pk).t 0) ((rowsAt g pk).A 0))))))) := by
  simp only [trueOutput, if_pos h, trueDigits, eval_bind, eval_map, xof, hash, eval_call, eval_pure, eval_shared]; rfl
/-- On the table `g`, the claim is accepted with an output other than the true one. -/
def Wrong (g : Bytes → P.Stream) (c : Bytes × Input × Bytes) : Prop :=
  eval g (verify P c.1 c.2.1 c.2.2) ≠ none ∧ eval g (verify P c.1 c.2.1 c.2.2) ≠ eval g (trueOutput P c.1 c.2.1)
/-- **Theorem 1 for any game** that is won only by a wrong claim among `l`. Only calls of XOF(2, ·) and H(1, ·) count. -/
theorem game_le (hP : P.Sized) (hE : Exceptions P P.T) {p : Hashing P α} {j q d h l : ℕ} (cp : Counted all (mark P) j q d h p)
    (game : α → Hashing P Prop) (claims : α → List (Bytes × Input × Bytes))
    (wins : ∀ g, ∀ y ∈ (fixed g p).support, True ∈ (fixed g (game y)).support → ∃ c ∈ (claims y).take l, Wrong g c) :
    (rom P).Pr (p >>= game) ≤ work (j * q) d (h + 2 * l) / 2 ^ P.T :=
  target_le hP (untrue hP hE) cp game claims fun g y hy w => (wins g y hy w).imp fun c hc =>
    ⟨hc.1, passes hc.2.1 fun e t => hc.2.2 (by rw [e, t, eval_trueOutput (length_of_accepts hc.2.1)])⟩
/-- Theorem 1 for counted programs. -/
theorem wrong_le (hP : P.Sized) (hE : Exceptions P P.T) (rule : Rule) (plain) (p : Hashing P (List (scheme P rule).Claim))
    (q d h l : ℕ) (cp : Counted all all 1 q d h p) (short : Short l fun _ => p) :
    (scheme P rule).wrong (rom P) ⟨trueOutput P, plain⟩ (fun _ => p) ≤ work q d (h + 2 * l) / 2 ^ P.T := by
  have := game_le (l := l) hP hE (counted_mark cp _) (fun y => anyOf y fun c => do
      let v ← verify P c.1 c.2.1 c.2.2; let t ← trueOutput P c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)) id fun g y hy w => by
    obtain ⟨c, hc, e⟩ := (eval_anyOf ..).1 (true_mem (noDraw_anyOf fun c => noDraw_bind (verify_noDraw P _ _ _) fun _ =>
      noDraw_bind (trueOutput_noDraw P _ _) fun _ => noDraw_pure _) w)
    simp only [eval_bind, eval_pure] at e
    exact ⟨c, by rwa [id, List.take_of_length_le (leaves_fixed g short y hy)], e⟩
  rwa [Nat.cast_one, one_mul] at this
theorem unique_of (hP : P.Sized) (hE : Exceptions P P.T) (rule : Rule) : Unique P rule :=
  ⟨trueOutput_noDraw P, fun A q d h cA l short =>
    wrong_le hP hE rule _ _ q d h l ((enters _ _ _ _ A _ _ _ _ _ cA).1 () _ _ (fun _ => id) fun _ => id) short⟩
theorem noForks_of (hP : P.Sized) (hE : Exceptions P P.T) (rule : Rule) : NoForks P rule := fun A q d h cA => by
  have := game_le (l := 2) hP hE ((enters _ _ _ _ A _ _ _ _ _ cA).1 () _ _ (fun _ => id) fun _ _ => rfl) (fun y => do
      let v ← verify P y.1.1 y.1.2.1 y.1.2.2; let w ← verify P y.1.1 y.1.2.1 y.2; pure (v ≠ none ∧ w ≠ none ∧ v ≠ w))
      (fun y => [y.1, (y.1.1, y.1.2.1, y.2)]) fun g y _ w => by
    have e := true_mem (noDraw_bind (verify_noDraw P _ _ _) fun _ => noDraw_bind (verify_noDraw P _ _ _) fun _ => noDraw_pure _) w
    simp only [eval_bind, eval_pure] at e
    by_cases t : eval g (verify P y.1.1 y.1.2.1 y.1.2.2) = eval g (trueOutput P y.1.1 y.1.2.1)
    exacts [⟨(y.1.1, y.1.2.1, y.2), by simp, e.2.1, fun u => e.2.2 (t.trans u.symm)⟩, ⟨y.1, by simp, e.1, t⟩]
  rwa [Nat.cast_one, one_mul, show (2 * (2 : ℕ) : ℝ) = 4 by norm_num] at this
theorem exceptions_mono {e e' : ℕ} (h : Exceptions P e) (l : e' ≤ e) : Exceptions P e' := fun K =>
  (h K).trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two l))
/-- The four sets meet the premises. -/
theorem sets : ∀ P ∈ [cat1, cat3, cat5, tight], P.Sized ∧ Exceptions P P.T := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨sized_cat1, exceptions_mono exceptions_cat1 (by decide)⟩, ⟨sized_cat3, exceptions_mono exceptions_cat3 (by decide)⟩,
    ⟨sized_cat5, exceptions_mono exceptions_cat5 (by decide)⟩, sized_tight, exceptions_mono exceptions_tight (by decide)⟩
theorem unique : ∀ P ∈ [cat1, cat3, cat5, tight], ∀ rule, Unique P rule := fun P h => unique_of (sets P h).1 (sets P h).2
theorem noForks : ∀ P ∈ [cat1, cat3, cat5, tight], ∀ rule, NoForks P rule := fun P h => noForks_of (sets P h).1 (sets P h).2
end Vrf.Lattice.UniqueProof
