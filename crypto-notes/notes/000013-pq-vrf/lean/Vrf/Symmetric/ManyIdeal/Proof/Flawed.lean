import Vrf.Symmetric.ManyIdeal.Proof.Bad
import Vrf.Symmetric.AnyKey.Proof.Crate
/-! # Public keys differ -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Vole Qrom Fintype Symmetric.Ideal Symmetric.Ideal.Many
open Common hiding beside right
open Quantum (Tabled)
open Keys (Key)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {In Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂} (m : ℕ)

def listed (he h₁ h₂) (_ : Unit) := (fun y => List.ofFn y.1) <$> ((frame X In e he h₁ h₂).keyed.crowd m).keygen
theorem flawed_le {E : Env _ (Two (Ans X In) V)} (hE : Tabled E all) (good : Key → Prop) {δ : ℝ} (hδ : mass (unif Key) {k | ¬ good k} ≤ δ) :
    (frame X In e he h₁ h₂).keyed.flawed m good E ≤ m * δ + m.choose 2 / 2 ^ 264 +
      E.Pr (do anyOf (← listed m he h₁ h₂ ()) fun pk => (Keys.Twice <| T.Opens · pk) <$> run e (X.read _ pk)) := by
  have δ0 : 0 ≤ δ := le_trans ENNReal.toReal_nonneg hδ
  let ev (y : Fin m → Math.Bits 128 × Key) := (∃ i ∈ Finset.univ, ¬ good (y i).2) ∨ Pile (fun _ b a => a = b) 1 y
  have a := Proof.pr_le_sum hE ((fun y => (∃ i, ¬ good (y.2 i)) ∨ ¬ Function.Injective y.1) <$> ((frame X In e he h₁ h₂).keyed.crowd m).keygen)
    ![ev <$> sample (unif _), do anyOf (← listed m he h₁ h₂ ()) fun pk => (Keys.Twice <| T.Opens · pk) <$> run e (X.read _ pk)] fun g => by
    let pk (y : Math.Bits 128 × Key) : PK := val g (run (In := In) e (X.commit _ y.1 y.2))
    have key : fixed g (frame X In e he h₁ h₂).keygen = (unif _).map fun y => (pk y, y.2) := by
      ext y
      simp only [← mean_ind_eq, mean_fixed_sample, mean_fixed_map, fixed_eq_val g (plain_run X e he (plain_commit X _ h₁ h₂ _ _)), mean_pure,
        mean_map, mean_unif_prod, pk]
    have op (y) : T.Opens (val g (run (In := In) e (X.read _ (pk y)))) (pk y) y.2 := by
      simp only [pk, run, val_via]; exact opens_commit X _ _ _ _
    have sd (y) : (pk y).1 = y.1 := by simp only [pk, run, Keys.Expand.commit, via_bind, val_bind, via_pure, val_pure]
    have tw (l) : mean (fixed g (anyOf l fun pk => (Keys.Twice <| T.Opens · pk) <$> run (In := In) e (X.read _ pk))) ind =
        ind (∃ p ∈ l, Keys.Twice (T.Opens (val g (run (In := In) e (X.read _ p))) p)) := by
      rw [mean_ind_true, fixed_true _ (noDraw_anyOf (fun _ => noDraw_map _ (plain_read X In he h₁ h₂ _)) _), val_anyOf]; simp only [val_map]
    simp only [Fin.sum_univ_two, Matrix.cons_val, ← mean_ind_true, listed, mean_fixed, mean_fixed_map, Math.fixed_each, key, Many.each_map, mean_map,
      ← unif_pi, Math.fixed_sample, tw, ← mean_add]
    refine mean_mono _ fun y _ => (ind_mono ?_).trans (ind_or_le ..)
    rintro (⟨i, h⟩ | h)
    · exact .inl (.inl ⟨i, by simp, h⟩)
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, h, ne⟩ := h
    by_cases c : (y i).2 = (y j).2
    · refine .inl (.inr ⟨y j, Finset.one_lt_card.2 ⟨i, ?_, j, by simp, ne⟩⟩)
      simpa using Prod.ext ((sd _).symm.trans ((congrArg Prod.fst h).trans (sd _))) c
    · exact .inr ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, _, _, c, h ▸ op (y i), op (y j)⟩
  rw [Fin.sum_univ_two] at a
  refine a.trans (add_le_add (one_le hE (by positivity) fun g => ?_) le_rfl)
  rw [← mean_ind_true, Matrix.cons_val_zero, mean_fixed_map, Math.fixed_sample, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (mean_ind_or_le ..).trans (add_le_add ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal δ) fun i _ => ?_).trans ?_))
    ((pile_le _ 1 (p := (card (Math.Bits 128 × Key) : ℝ≥0∞)⁻¹) fun _ b => by rw [mean_ind_eq, unif_apply]).trans_eq ?_))
  · rw [mean_coord i fun y : Math.Bits 128 × Key => ind (¬ good y.2), mean_unif_prod]
    exact mean_le _ fun _ _ => Select.le_of_mass hδ
  · simp [ENNReal.ofReal_mul]
  · rw [pow_two, mul_assoc, ← mul_assoc (card _ : ℝ≥0∞), ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, card_prod, card_key,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.ofReal_pow zero_le_two]
    simp only [card_fun, ZMod.card, card_fin, ← pow_add]; norm_num
theorem listed_short : Core.Short m (listed (X := X) (In := In) (e := e) m he h₁ h₂) := Hop.leaves_map _ fun _ => by simp
attribute [local irreducible] Law.Calls NoDraw
theorem listed_calls {j} (c₁ : ∀ d, Law.Calls all (X.x₁ d) j) (c₂ : ∀ d, Law.Calls all (X.x₂ d) j) (c : ∀ z, Law.Calls all (e z) 1) :
    Law.Calls all (listed (X := X) (In := In) (e := e) m he h₁ h₂ ()) (m * (3 + 2 * j)) := by
  have r {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q' R' α} {j} (h : Law.Calls all p j) : Law.Calls all (Core.right (R := R) p) j :=
    lawCalls_mono (Hop.calls_via (k := 1) (c' := all) h fun z => Hop.calls_call (R := Two R R') (.inr z) le_rfl) (one_mul _).le
  have h (z) : Law.Calls all (X.hash (fun _ : PK × In => Block) z) 1 := Hop.calls_call _ le_rfl
  have k (s k) : Law.Calls all (run (In := In) e (X.commit _ s k)) (3 + 2 * j) := by
    have : Law.Calls all (X.commit (fun _ : PK × In => Block) s k) _ :=
      lawCalls_bind (h _) fun c => lawCalls_bind (lawCalls_bind (h _) fun d => r (c₁ d)) fun a =>
        lawCalls_bind (lawCalls_bind (h _) fun d => r (c₂ d)) fun a' => calls_pure _
    unfold run
    refine lawCalls_mono (Hop.calls_via (k := 1) this fun z => ?_) (by omega)
    rcases z with z | z
    exacts [Hop.calls_call (R := Two (Ans X In) V) (.inl z) le_rfl, r (c z)]
  refine lawCalls_map _ (lawCalls_map _ (Hop.calls_each fun _ => ?_))
  unfold Law.Calls; intro s _; unfold Law.Calls; intro k' _; exact lawCalls_map _ (k s k')
theorem flawed : Flawed := fun In m => by
  have m0 := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  refine ⟨fun u => ?_, fun Z V ν => ?_⟩
  · have := twice_le (In := In) (X := expand) (c := shared (params In u)) (Keys.theoremACounter _ _ _ _ _ _) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim))
      plain_stream plain_stream (Proof.whole_tabled (Proof.whole_beside
      (Proof.whole_random _) (Proof.whole_table ..)) _) (via_apart (P := params In u))
      (fun | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => reads_call rfl le_rfl)
      (fun _ => rfl) (fun | .inl _ => rfl) id _ (fun _ _ => id) (.classical _) m _
      (listed_calls (X := expand) (e := shared (params In u)) (he := Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) (h₁ := plain_stream) (h₂ := plain_stream) m (j := 320)
        (calls_stream _ _) (calls_stream _ _) fun | .inl _ => Hop.calls_call _ le_rfl) (listed_short m)
    refine (flawed_le m (Proof.whole_tabled (whole_aes u) _) _ (δ := 0) (by simp [mass])).trans ((add_le_add le_rfl this).trans ?_)
    simp only [Effort.work, twinErr]; push_cast; linarith
  · rw [rom_eq]
    have := twice_le (In := In) (V := V) (X := direct) (c := (·.elim)) (Keys.theoremA.2 _ _ _ _ (.pure ()) fun _ _ => ()) (·.elim) noDraw_pure noDraw_pure
      (Quantum.Lifting.tabled_random ν all) (Via.left.onLeft _) (fun | .inl _ | .inr _ => reads_call rfl le_rfl) (fun _ => rfl) (·.elim)
      id _ (fun _ _ => id) (.classical _) m _ (listed_calls (X := direct) (e := (·.elim)) (he := (·.elim)) (h₁ := noDraw_pure) (h₂ := noDraw_pure) m (j := 0)
        calls_pure calls_pure (·.elim)) (listed_short m)
    refine (flawed_le m (Normal.tabled_beside (tabled_keys direct) ν) _ (δ := 1 / 2 ^ 128) (by simpa using (mass_offset 0).le)).trans
      ((add_le_add le_rfl this).trans ?_)
    simp only [Effort.work, twinErr]; push_cast; linarith
end Vrf.Symmetric.AsconVrf
