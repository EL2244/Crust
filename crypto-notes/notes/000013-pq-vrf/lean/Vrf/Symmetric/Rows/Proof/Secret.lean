import Vrf.Symmetric.Rows.Proof.AnyKey
import Vrf.Symmetric.Rows.Proof.Side
import Vrf.Symmetric.Secret.Proof.Ascon
/-! # Rows are pseudorandom if their listing game is hard -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Fintype AsconVrf
open Common hiding beside right
variable {G Z α : Type} {RG : G → Type} {V : Z → Type}

theorem quiet_left (m : Z → Bool) (p : Prog G RG α) : Law.Calls (Sum.elim (fun _ => false) m) (left (R' := V) p) 0 :=
  calls_left (calls_none _ fun _ => rfl)
theorem pr_left (E : Env G RG) (E' : Env Z V) (f : α → Prop) (p : Prog G RG α) : (beside E E').Pr (f <$> left p) = E.Pr (f <$> p) := by
  rw [(Via.left (E := E) (E' := E')).pr, via_map]; rfl
theorem leanSecret : LeanSecret := by
  intro G RG t R Γ C d c b s E hx ho hp hE r y₀ A u n hA hc L N
  have hT := Proof.whole_tabled hE Qrom.all
  have H := leanHidesDirect L _ _ _ _ _ _ (2 ^ 256) ((directCases _ _).2 ((), fun _ _ => ())) hp.exact (C.graded hx.graded) trivial one_pos
    (by positivity) (show (2 ^ 256 : ℝ) ≤ card s.Salt by rw [hp.salt]; exact_mod_cast le_rfl) (by rw [hp.digest]; exact_mod_cast le_rfl)
    (by rw [card_fun, ZMod.card, card_fin, Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ one_le_two hc)
  have := hidden _ _ _ _ _ _ _ _ (R.frame _) _ _ (R.leanSystem Γ C d c s (.derived r)) (leanHiding L ((), fun _ _ => ())) hashedSubjects dress
    (Nizk.rom E Pt.law) _ .none (R.offset · ≠ 0) False y₀ _ (rom_eq E _ ▸ steady_of_tabled (Qrom.Normal.tabled_beside hT _))
    ((looseWorlds _ _ _ hT).1 _ _ _ _ _ hashedSubjects_law)
    (fun σ s w => renamings.1 L _ _ _ _ _ _ _ _ σ s w rfl rfl rfl rfl) (calls_left_right _) (fun _ => calls_left_right _)
    ((R.framed _ Γ _ _ 4 C hx ho _).2.2 _ _ _ _).2 ⟨fun _ => true, fun _ h => absurd rfl h, quiet_left _ _, fun _ => quiet_left _ _⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> rfl) False.elim (fun _ _ => rfl)
    (fun B q n f => ((watchCounts.1 _ _ _ _ _ _ _ B).1.symm ▸ H _ _ _ B q n f :)) _ (unif Cipher.Dg) A u n 0 0 (calls_left_right _)
    (fun _ => calls_left_right _) (fun k => (hA k).1) fun k => (hA k).2
  refine this.trans_eq ?_
  rw [rom_eq, show Keyed.listing _ _ _ = _ from (held _ _ _ _ _ (R.keyed R.offset) _ _).1 E, pr_left]
  simp only [not_not, Vole.shared, Nat.add_zero, Nat.mul_zero, Direct.zero, N]
  unfold Direct.leanLister; ring
theorem aesSecret : AesSecret := by
  intro G RG _ t R u C d ρ hx ho ok ex P ν y₀ A q n hν f₁ ne f₂ hA
  have hW : Whole (Env.random ρ) := Proof.whole_random _
  have := hidden _ _ _ _ _ _ _ _ (R.frame _) _ _ (R.aesSystem u C d) (Cipher.system₂ P (2 * ν))
    saltSubjects dress (beside (.random ρ) (Cipher.ideal P)) _ (wary _) (fun _ => True) True y₀ (Cipher.hideErr₂ P ν)
    (steady_of_tabled (Proof.whole_tabled (Proof.whole_beside hW whole_ideal) _))
    ((looseWorlds _ _ _ (Proof.whole_tabled hW _)).2.2 _ hW) (fun σ s w => renamings.2 P Stmt.name 0 (2 * ν) σ s w rfl)
    (quiet_left _ _) (fun _ => quiet_left _ _) (params_honest R u C d hx ho _ fun _ => rfl)
    ⟨fun z => !(z matches .inr (.inr _)), fun z hz => ?_, quiet_left _ _, fun _ => quiet_left _ _⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> rfl)
    (fun _ g s w => ⟨_, (Math.fixed_seq ..).trans ((congrArg (PMF.bind · _) (Math.fixed_sample ..)).trans ((PMF.pure_bind ..).trans
      (fixed_eq_val g (Cipher.noDraw_prove _ _))))⟩) (absurd trivial)
    (fun B q n f => ((watchCounts.2 _ _ _ B).symm ▸ Cipher.hides₂ _ ν f₁ ne f₂ ok ex
      (params_graded R u C d hx.graded) hν _ _ _ B q n f :)) _ (unif Cipher.Dg) A q n 0 0 (calls_left_right _)
    (fun _ => calls_left_right _) (fun k => (hA k).1) fun k => (hA k).2
  · rw [Nizk.pr_zero _ (Hop.leaves_map _ fun _ => not_not.2 trivial), add_zero,
      show Keyed.listing _ _ _ = _ from (held _ _ _ _ _ (R.keyed R.offset) _ _).1 _] at this
    exact this.trans_eq (add_comm ..)
  · rcases z with z | z | z
    exacts [absurd rfl hz, absurd rfl hz, ⟨rfl, fun u v =>
      (congrArg (List.take _) (List.flatMap_eq_nil_iff.2 fun y _ => by cases y.2 <;> rfl)).trans List.take_nil⟩]
theorem kept_eq {M : Type} (o : G → Bool) : (kept (onOracle o) : (G ⊕ Z) ⊕ M → Bool) = onOracle (Sum.elim o fun _ => false) :=
  funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
theorem budget_hold {O : Type} {C : Keyed G RG O} (E : Env Z V) {B : (beneath C V).values.guessing.Player (List O)} {o h n g m}
    (b : ∀ pk, Law.Calls (onOracle (Sum.elim o fun _ => false)) (B pk) h ∧ Law.Calls onValue (B pk) n ∧ Law.Calls onGuess (B pk) g ∧
      Ends (·.length ≤ m) (B pk)) : Budget (C := C) (fun pk => hold E (B pk)) o h n g m :=
  have H := (held _ _ _ _ _ C E B).2
  ⟨fun pk => (H pk).1 _ _ (kept_eq o ▸ (b pk).1),
    fun pk => (H pk).1 _ _ (by convert (b pk).2.1; funext c; rcases c with (_ | _) | _ | _ | _ <;> rfl),
    fun pk => (H pk).1 _ _ (by convert (b pk).2.2.1; funext c; rcases c with (_ | _) | _ | (_ | _) | _ <;> rfl), fun pk => (H pk).2 _ (b pk).2.2.2⟩
theorem budgets : Budgets := by
  intro G RG t R o b c y₀ q n l h v ⟨⟨a, ha⟩, hb, hc⟩
  have cs {Z} (V : Z → Type) : (R.frame V).Costs (Sum.elim o fun _ => false) a b c 0 0 :=
    ⟨calls_left ha, fun _ => calls_left (hb _), hc, fun _ _ _ => trivial, fun _ _ => trivial⟩
  refine ⟨fun Γ C d e s co B hA hB => budget_hold _ fun pk => ?_, fun u C d ν B hA hB => budget_hold _ fun pk => ?_⟩
  · let L := R.lean Γ C d e s co 1
    have := reductionCounts _ _ _ _ _ _ _ _ (R.frame _) _ _ (R.leanSystem Γ C d e s co) (leanHiding L ((), fun _ _ => ())) hashedSubjects dress .none
      False y₀ _ (unif Cipher.Dg) B q n l h 0 pk (fun _ => calls_left_right _) (fun k => (hA k).1) (fun k => (hA k).2) (fun k => (hB k).1)
      fun k => (hB k).2.1
    exact ⟨this.2.2.2.2 o v a b c 0 0 (cs _) fun k => (hB k).2.2, this.1, by simpa using this.2.1 0 fun _ => le_rfl,
      by simpa using this.2.2.1 1 0 (fun _ _ => List.length_take_le ..) fun _ _ => trivial⟩
  · let P := R.params u C d
    have := reductionCounts _ _ _ _ _ _ _ _ (R.frame _) _ _ (R.aesSystem u C d) (Cipher.system₂ P (2 * ν)) saltSubjects dress (wary P)
      True y₀ _ (unif Cipher.Dg) B q n l h 0 pk (fun _ => calls_left_right _) (fun k => (hA k).1) (fun k => (hA k).2) (fun k => (hB k).1)
      fun k => (hB k).2.1
    exact ⟨this.2.2.2.2 o v a b c 0 0 (cs _) fun k => (hB k).2.2, this.1,
      by simpa using this.2.1 1 fun z => by rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted],
      this.2.2.1 _ _ (fun _ _ => List.length_take_le ..) fun s π => (brief_cipher (P := P) id s π).2.law⟩
end Vrf.Symmetric.Rows
