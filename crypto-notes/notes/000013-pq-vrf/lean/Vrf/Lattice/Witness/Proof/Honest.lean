import Vrf.Lattice.Witness.Proof.Guess
import Quantum.Lift.Proof.Ladder
/-! # The true output, under any key and under honest keys -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Common.Hop Vrf.Core Vrf.Math Quantum Vrf.Qrom UniqueProof
open scoped ENNReal
variable {P : Params} {α β : Type}

theorem varies (h : 32 ≤ P.stream) : Varies P := fun pk x x' l ne => by
  have law := Unbias.Main.independent_of h 2 ![(pk, x), (pk, x')]
    (fun i j e => by fin_cases i <;> fin_cases j <;> simp_all [ne.symm]) fun i => by fin_cases i <;> exact l
  refine (steady_rom.eq (q := (fun o => o 0 = o 1) <$> each 2 fun i => trueOutput P (![(pk, x), (pk, x')] i).1 (![(pk, x), (pk, x')] i).2)
    fun g => ?_).trans ?_
  · rw [fixed_eval g (noDraw_bind (trueOutput_noDraw _ _ _) fun _ => noDraw_bind (trueOutput_noDraw _ _ _) fun _ => noDraw_pure _),
      fixed_eval g (noDraw_map _ (noDraw_each fun _ => trueOutput_noDraw _ _ _))]
    simp only [eval_bind, eval_pure, eval_map, eval_each]; rfl
  · rw [Env.Pr, Env.law_map, law, ← mean_ind_true, Common.mean_map, Common.mean_map,
      ← mean_unif_congr (finTwoArrowEquiv Output).symm, mean_unif_prod]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq, mean_point, Common.mean_const,
      card_output]
    simp
/-- Some listed claim is accepted with an output other than the true one. -/
def wrongs (l : List (Bytes × Input × Bytes)) : Hashing P Prop :=
  anyOf l fun c => do let v ← verify P c.1 c.2.1 c.2.2; let t ← trueOutput P c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)
theorem noDraw_wrongs (l) : NoDraw (wrongs (P := P) l) :=
  noDraw_anyOf fun _ => noDraw_bind (verify_noDraw _ _ _ _) fun _ => noDraw_bind (trueOutput_noDraw _ _ _) fun _ => noDraw_pure _
theorem eval_wrongs (g : Bytes → P.Stream) (l) : eval g (wrongs l) ↔ ∃ c ∈ l, Wrong g c := by
  simp only [wrongs, eval_anyOf, eval_bind, eval_pure, Wrong]
theorem wrongs_le (hP : P.Sized) (hE : Exceptions P P.T) {p : Hashing P (List (Bytes × Input × Bytes))} {j q d h l : ℕ}
    (cp : Counted all (mark P) j q d h p) (short : Leaves (·.length ≤ l) p) :
    (rom P).Pr (p >>= wrongs) ≤ work (j * q) d (h + 2 * l) / 2 ^ P.T :=
  game_le (l := l) hP hE cp wrongs id fun g y hy w => by
    obtain ⟨c, hc, e⟩ := (eval_wrongs g y).1 (true_mem (noDraw_wrongs y) w)
    exact ⟨c, by rwa [id, List.take_of_length_le (leaves_fixed g short y hy)], e⟩
/-- Three endings of one program, where the first implies one of the others. -/
theorem split (p : Hashing P α) {f₁ f₂ f₃ : α → Hashing P Prop} (n₁ : ∀ a, NoDraw (f₁ a)) (n₂ : ∀ a, NoDraw (f₂ a)) (n₃ : ∀ a, NoDraw (f₃ a))
    (h : ∀ g a, eval g (f₁ a) → eval g (f₂ a) ∨ eval g (f₃ a)) :
    (rom P).Pr (p >>= f₁) ≤ (rom P).Pr (p >>= f₂) + (rom P).Pr (p >>= f₃) := by
  refine (steady_rom.pr_le_add le_rfl fun g => ?_).trans_eq (add_zero _)
  simp only [ENNReal.ofReal_zero, add_zero, ← mean_ind_true, fixed_seq, Common.mean_bind, ← Common.mean_add]
  refine Common.mean_mono _ fun a _ => ?_
  rw [fixed_eval g (n₁ a), fixed_eval g (n₂ a), fixed_eval g (n₃ a)]
  simp only [Common.mean_pure]
  exact (ind_mono (h g a)).trans (ind_or_le ..)
variable (rule : Rule)
/-- The claim that an honest proof makes. -/
def honest (pk : Bytes) (k : SecretKey P) (x : Input) (rnd : Seed) : Hashing P (List (Bytes × Input × Bytes)) :=
  (fun r => (r.1.map (pk, x, ·)).toList) <$> prove rule k x rnd
theorem noDraw_fails (pk) (k : SecretKey P × SecretKey P) (x rnd) : NoDraw ((scheme P rule).fails true pk k x rnd) :=
  noDraw_bind (noDraw_map _ (evaluate_noDraw _ _ _)) fun _ => noDraw_bind (noDraw_map _ (prove_noDraw _ _ _ _ _)) fun r => by
    rcases r with ⟨⟨_ | p, _⟩, _⟩
    exacts [trivial, noDraw_map _ (verify_noDraw _ _ _ _)]
theorem fails_or (g : Bytes → P.Stream) (pk) (k : SecretKey P × SecretKey P) (x rnd)
    (h : eval g (trueOutput P pk x) ≠ some (eval g (evaluate P k.1 x))) :
    (∃ c ∈ eval g (honest rule pk k.2 x rnd), Wrong g c) ∨ eval g ((scheme P rule).fails true pk k x rnd) := by
  simp only [honest, Scheme.fails, eval_bind, eval_map]
  rcases eval g (prove rule k.2 x rnd) with ⟨_ | p, _⟩
  · exact .inr trivial
  refine or_iff_not_imp_right.2 fun n => ⟨(pk, x, p), by simp, ?_⟩
  simp only [Option.elim_some, eval_map, not_or, not_not] at n
  exact ⟨n.1, fun e => h (e.symm.trans n.2)⟩
theorem short_honest (pk) (k : SecretKey P) (x rnd) : Leaves (·.length ≤ 1) (honest rule pk k x rnd) :=
  leaves_bind (leaves_true _) fun r _ => Option.length_toList_le
theorem work_zero (c : ℝ) (h : 0 ≤ c) : work 0 0 c = c := by simp [work, Real.sq_sqrt h]

theorem trueIsHonest (hP : P.Sized) (hE : Exceptions P P.T) : TrueIsHonest P rule := fun x rnd => by
  have s := split (keygen P) (f₁ := fun k => do pure ((← trueOutput P k.1 x) ≠ some (← evaluate P k.2 x)))
    (f₂ := fun k => honest rule k.1 k.2 x rnd >>= wrongs) (f₃ := fun k => (scheme P rule).fails true k.1 (k.2, k.2) x rnd)
    (fun _ => noDraw_bind (trueOutput_noDraw _ _ _) fun _ => noDraw_bind (evaluate_noDraw _ _ _) fun _ => noDraw_pure _)
    (fun _ => noDraw_bind (noDraw_map _ (prove_noDraw _ _ _ _ _)) noDraw_wrongs) (fun _ => noDraw_fails _ _ _ _ _) fun g k w => by
      simp only [eval_bind, eval_pure] at w
      rw [eval_bind, eval_wrongs]; exact fails_or rule g k.1 (k.2, k.2) x rnd w
  have c : Law.Calls (mark P) (keygen P >>= fun k => honest rule k.1 k.2 x rnd) (8 + 8193) :=
    ((keygen_calls P _).bind fun k => ((prove_total P x k.2 rnd rule).calls _).map).law
  have b := wrongs_le (l := 1) hP hE ((counting.2.1 _ _ _ _ all _).1 _ c) (leaves_bind (leaves_true _) fun _ _ => short_honest _ _ _ _ _)
  rw [LawfulMonad.bind_assoc, Nat.cast_zero, mul_zero, work_zero _ (by positivity)] at b
  refine s.trans ((add_comm _ _).trans_le (add_le_add le_rfl (b.trans_eq ?_)))
  norm_num
end Vrf.Lattice.Witness
