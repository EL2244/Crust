import Vrf.Ring.Statement.Ascon
import Vrf.Ring.Proof.ComColl
import Vrf.Ring.Proof.ComCount
/-! # Committing of the mode on an ideal permutation -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal
open scoped ENNReal
variable {W₀ : Ideal.World} {A B K α : Type} [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] (i o : K →+ B)

theorem calls_bind_leaves {Q β : Type} {R : Q → Type} {m : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    {a b : ℕ} (hp : p.Calls m a) (hl : Leaves P p) (hf : ∀ x, P x → (f x).Calls m b) : (p.bind f).Calls m (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hl).mono (Nat.le_add_left _ _)
  | draw l k ih => exact fun c => ih c (hp c) (hl c)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), fun r => (ih r (hp.2 r) (hl r)).mono (by have := hp.1; omega)⟩

/-- The calls of the attacker. -/
abbrev ComProg (W₀ : Ideal.World) (A B α : Type) [Fintype A] [Fintype B] [AddCommGroup B] :=
  Prog ((ideal W₀ A B).Z ⊕ A × B) (Two (ideal W₀ A B).R fun _ => Unit) α
/-- Evaluates the permutation at each listed key. -/
def evalAll (H : A → B) : List ((A × B) × K) → ComProg W₀ A B Unit
  | [] => .ret ()
  | c :: l => .ask (.inl (permCall (H c.1.1 + i c.2))) fun _ => evalAll H l
theorem evalAll_calls (H : A → B) (l : List ((A × B) × K)) : (evalAll (W₀ := W₀) i H l).Calls countedOr l.length := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ => ih⟩
theorem evalAll_run {F : Fn (ideal W₀ A B) K A B} (L : Labeller F) (ω) (H : A → B) (l : List ((A × B) × K)) (s) :
    ∃ log, lawWith (comRun L ω) (evalAll i H l) s = .pure ((), log, s.2) ∧ (∀ z ∈ s.1, z ∈ log) ∧
      ∀ c ∈ l, permCall (H c.1.1 + i c.2) ∈ log := by
  induction l generalizing s with
  | nil => exact ⟨s.1, rfl, fun _ h => h, fun _ h => nomatch h⟩
  | cons c l ih =>
    obtain ⟨log, h1, h2, h3⟩ := ih (permCall (H c.1.1 + i c.2) :: s.1, s.2)
    exact ⟨log, (PMF.pure_bind _ _).trans h1, fun z hz => h2 z (List.mem_cons_of_mem _ hz),
      List.forall_mem_cons.2 ⟨h2 _ List.mem_cons_self, h3⟩⟩

/-- The entries of the permutation that the calls read. -/
def entries (P : Equiv.Perm B) (log : List (ideal W₀ A B).Z) : Entries Unit B :=
  log.filterMap fun | .inl (.inr z) => some (entry ((), z) (answer (fun _ => P) ((), z))) | _ => none
theorem mem_entries (ω : (ideal W₀ A B).Ω) (log) (x y : B) :
    ((), x, y) ∈ entries ω.1.2 log ↔ Asked ω log x ∧ (ω.1.2 : Equiv.Perm B) x = y := by
  simp only [entries, List.mem_filterMap, Asked, permCall]
  constructor
  · rintro ⟨((a | x' | y') | z), hz, e⟩
    · cases e
    · cases e; exact ⟨.inl hz, rfl⟩
    · cases e
      have : (ω.1.2 : Equiv.Perm B) (answer (fun _ => ω.1.2) ((), .inr y)) = y := Equiv.apply_symm_apply _ _
      exact ⟨.inr (this.symm ▸ hz), this⟩
    · cases e
  · rintro ⟨h | h, rfl⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, by simp [entry, answer]⟩
theorem label_eq (ω : (ideal W₀ A B).Ω) (log) (p : A × B) :
    (tableLabeller i o).label ω log p.1 p.2 = labelOf i o ω.1.1 (entries ω.1.2 log) p := by
  have : (fun k => Asked ω log ((ω.1.1 : A → B) p.1 + i k) ∧ (mode (W₀ := W₀) i o k p.1).val ω = p.2)
      = fun k => ((), (ω.1.1 : A → B) p.1 + i k, p.2 - o k) ∈ entries ω.1.2 log := by
    funext k; rw [mem_entries, eq_sub_iff_add_eq]; rfl
  have e : ∀ {P P' : K → Prop}, P = P' → (if h : ∃ k, P k then some h.choose else none)
      = if h : ∃ k, P' k then some h.choose else none := by rintro _ _ rfl; rfl
  exact e this

/-- Answers the hash and the further oracles from their tables. -/
def rename (H : A → B) (ω₀ : W₀.Ω) : (c : (ideal W₀ A B).Z ⊕ A × B) →
    Prog ((B ⊕ B) ⊕ A × B) (Two (fun _ => B) fun _ => Unit) (Two (ideal W₀ A B).R (fun _ => Unit) c)
  | .inl (.inl (.inl a)) => .ret (H a)
  | .inl (.inl (.inr z)) => call (R := Two (fun _ => B) fun _ => Unit) (.inl z)
  | .inl (.inr z) => .ret (W₀.g ω₀ z)
  | .inr p => call (R := Two (fun _ => B) fun _ => Unit) (.inr p)
theorem rename_calls (H : A → B) (ω₀ : W₀.Ω) (c) : (rename H ω₀ c).Calls (fun _ => true) (1 * (countedOr c).toNat) := by
  rcases c with ((a | z) | z) | p
  exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]

theorem run_rename (H : A → B) (P : Equiv.Perm B) (ω₀ : W₀.Ω) (p : ComProg W₀ A B α) :
    (lawWith (comRun (tableLabeller i o) ((H, P), ω₀)) p ([], fun _ => none)).map (fun r => (r.1, r.2.2, entries P r.2.1))
      = lawWith (Lazy.beside (readPerm P) fun c lab T => .pure ((), presentTo i o H c lab T)) (p.via (rename H ω₀))
        (fun _ => none, []) := by
  rw [lawWith_via]
  refine lawWith_abs (fun s : Seen (ideal W₀ A B) K A B => (s.2, entries P s.1)) (fun c s => ?_) p _
  rcases c with ((a | z) | z) | c
  · exact PMF.pure_map _ _
  · simp only [rename, lawWith_call, comRun, Lazy.beside, readPerm, readCipher, PMF.pure_map]; rfl
  · exact PMF.pure_map _ _
  · simp only [rename, lawWith_call, comRun, Lazy.beside, PMF.pure_map, Labeller.present, presentTo, label_eq]
    split <;> rfl

theorem not_good_le (hi : Injective i) (p : ComProg W₀ A B α) {q : ℕ} (hp : p.Calls countedOr q) (H : A → B) (ω₀ : W₀.Ω) :
    mean (Ideal.World.perm B).μ (fun P => mean (lawWith (Lazy.beside (readPerm P) fun c lab T =>
      .pure ((), presentTo i o H c lab T)) (p.via (rename H ω₀)) (fun _ => none, [])) fun r => ind (¬ ComGood i o H r.2.1 r.2.2))
      ≤ q * (((q * Nat.card o.ker : ℕ) : ℝ≥0∞) / (Fintype.card B - q : ℕ)) := by
  refine perm_union _ (o := fun _ => true) (fun _ => rfl) (ComGood i o H) weight _ q (fun x s T _ r hr => ?_)
    (fun _ _ g => g.rep) (fun z s T _ l g _ => g.few hi l z) (by simpa using Prog.Calls.via (rename_calls H ω₀) hp)
    (by simp [weight]) ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  exact ⟨weight_present x, fun g => g.present x⟩

theorem com_fixed_le (hi : Injective i) (B' : ComAdv (ideal W₀ A B) K A B) {c n q : ℕ} (hc : B'.Calls countedOr c)
    (hn : Leaves (·.length ≤ n) B') (hq : c + n ≤ q) (H : A → B) (ω₀ : W₀.Ω) :
    mean (Ideal.World.perm B).μ (fun P => mean (lawWith (comRun (tableLabeller i o) ((H, P), ω₀)) B' ([], fun _ => none))
      fun r => ind (Wins (mode i o) ((H, P), ω₀) r.1 r.2.2))
      ≤ q * (((q * Nat.card o.ker : ℕ) : ℝ≥0∞) / (Fintype.card B - q : ℕ)) := by
  have hp : (B'.bind (evalAll i H)).Calls countedOr q :=
    (calls_bind_leaves hc hn fun l hl => (evalAll_calls i H l).mono hl).mono hq
  refine .trans (mean_mono _ fun P _ => ?_) (not_good_le i o hi _ hp H ω₀)
  rw [← run_rename, mean_map, lawWith_bind, mean_bind]
  refine mean_mono _ fun r _ => ?_
  obtain ⟨log, h1, -, h3⟩ := evalAll_run i (tableLabeller i o) ((H, P), ω₀) H r.1 r.2
  rw [h1, mean_pure]
  refine ind_mono fun ⟨c, hc, hv, u, hu, hne⟩ g => hne (g.2 c.1.1 c.1.2 u c.2 hu ?_)
  exact (mem_entries (W₀ := W₀) ((H, P), ω₀) log _ _).2 ⟨.inl (h3 c hc), eq_sub_iff_add_eq.2 hv⟩

theorem com_le_one {W : Ideal.World} {V : Type} {F : Fn W K A V} (L : Labeller F) (B : ComAdv W K A V) : com L B ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _)

theorem idealCom : IdealCom := fun W₀ A B K _ _ _ _ i o hi B' c n q hc hn hq => by
  have := Finite.of_injective i hi
  have hN : (1 : ℝ) ≤ Nat.card o.ker := Nat.one_le_cast.2 Nat.card_pos
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  by_cases h : 2 * q ≤ Fintype.card B
  · have hq' : q < Fintype.card B := by have : 0 < Fintype.card B := Fintype.card_pos; omega
    have h2 : (2 * q : ℝ) ≤ Fintype.card B := by exact_mod_cast h
    rw [com_eq, mean_prod']
    refine (ENNReal.toReal_mono (b := q * (((q * Nat.card o.ker : ℕ) : ℝ≥0∞) / (Fintype.card B - q : ℕ))) ?_
      (mean_le _ fun ω₀ _ => ?_)).trans ?_
    · exact ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.2 (by omega)))
    · rw [mean_prod]; exact mean_le _ fun H _ => com_fixed_le i o hi B' hc hn hq H ω₀
    · rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        Nat.cast_sub hq'.le, Nat.cast_mul, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hB]
      have : (0 : ℝ) ≤ (q : ℝ) ^ 2 * Nat.card o.ker := by positivity
      nlinarith
  · have h2 : (Fintype.card B : ℝ) ≤ 2 * q := by exact_mod_cast (not_le.1 h).le
    have h1 : (1 : ℝ) ≤ q := by have : 0 < Fintype.card B := Fintype.card_pos; exact_mod_cast (by omega : 1 ≤ q)
    refine (com_le_one _ _).trans ((one_le_div hB).2 (h2.trans ?_))
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * q ^ 2)]

theorem idealComAscon : IdealComAscon := fun W₀ A B K _ _ _ _ _ i o hB _ hi hk B' c n q hc hn hq => by
  refine (idealCom W₀ A _ _ i o hi B' c n q hc hn hq).trans (le_of_eq ?_)
  rw [hk, hB]
  push_cast
  rw [show (2 : ℝ) ^ 320 = 2 ^ 33 * 2 ^ 287 by rw [← pow_add]]
  generalize (2 : ℝ) ^ 287 = x
  ring
end Vrf.Ring
