import Vrf.Qrom.Proof.Normal.InnerChal
/-! # A target hidden in a pool -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q In Aux Out Proof Leak SK α β : Type} {R : Q → Type} {n r : ℕ}

/-- The challenger that serves the entries in M alone. -/
def Rules.within (ρ : Rules n In Aux Out Proof Leak SK) (M : Fin n → In → Prop) : Rules n In Aux Out Proof (Option Leak) SK :=
  { ρ with
    val := fun i k x => if M i x then ρ.val i k x else none
    prove := fun i k x a => if M i x then (ρ.prove i k x a).map fun y => ((y.1.1, some y.1.2), y.2) else .pure ((none, none), k) }
theorem hit_note {b : Bool} {c} {l : Marks n In} {e} : Hit (note b c l) e ↔ (b ∧ ((e.1, some e.2) = c ∨ (e.1, none) = c)) ∨ Hit l e := by
  simp only [Hit, mem_note]; tauto
theorem hit_cons {c} {l : Marks n In} {e} : Hit (c :: l) e ↔ ((e.1, some e.2) = c ∨ (e.1, none) = c) ∨ Hit l e := by
  simp only [Hit, List.mem_cons]; tauto
theorem ite_inst {γ : Type 1} (c : Prop) (i j : Decidable c) (a b : γ) : @ite γ c i a b = @ite γ c j a b := by congr
/-- A part of a uniform value may be drawn anew. -/
theorem mean_lens [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (get : α → β) (set : α → β → α) (h₁ : ∀ a b, get (set a b) = b)
    (h₂ : ∀ a b, set (set a b) (get a) = a) (Ψ : β → α → ℝ≥0∞) :
    mean (unif β) (fun b => mean (unif α) fun a => Ψ b (set a b)) = mean (unif α) fun a => Ψ (get a) a := by
  have i : Involutive fun y : β × α => (get y.2, set y.2 y.1) := fun y => by simp only [h₁, h₂]
  have := mean_unif_equiv i.toPerm fun y => Ψ (get y.2) y.2
  simpa only [mean_unif_prod, Involutive.coe_toPerm, h₁, mean_const] using this
theorem mean_hidden [NeZero n] [NeZero r] [Fintype α] [Nonempty α] (Ψ : Fin n × α → (Fin n → Fin r → α) → ℝ≥0∞) :
    ∑ c : Fin n × Fin r, mean (unif (Fin n → Fin r → α)) (fun u => Ψ (c.1, u c.1 c.2) u) = ENNReal.ofReal (n * r) *
      mean (unif (Fin n × α)) fun e => mean (unif (Fin n → Fin r → α)) fun u => mean (unif (Fin r)) fun j =>
        Ψ e (update u e.1 (update (u e.1) j e.2)) := by
  have e (i : Fin n) : (mean (unif α) fun w => mean (unif (Fin n → Fin r → α)) fun u => mean (unif (Fin r)) fun j =>
      Ψ (i, w) (update u i (update (u i) j w))) = mean (unif (Fin r)) fun j => mean (unif (Fin n → Fin r → α)) fun u => Ψ (i, u i j) u := by
    refine (mean_congr _ fun w _ => mean_comm ..).trans ((mean_comm ..).trans (mean_congr _ fun j _ => ?_))
    exact mean_lens (fun u => u i j) (fun u w => update u i (update (u i) j w)) (by simp) (by simp) fun w => Ψ (i, w)
  rw [mean_unif_prod]; simp only [e]
  rw [← mean_unif_prod fun c : Fin n × Fin r => mean (unif (Fin n → Fin r → α)) fun u => Ψ (c.1, u c.1 c.2) u, mean_unif (α := Fin n × Fin r),
    ← Nat.cast_mul, ENNReal.ofReal_natCast, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 (mul_ne_zero (NeZero.ne _) (NeZero.ne _))) (ENNReal.natCast_ne_top _)]
variable {S : Scheme Q R} [Fintype S.In] [Nonempty S.In] {corrupt asked : Bool} (g : (x : Q) → R x)
theorem rules_pooled (pk : Fin n → S.PK × (Fin r → S.In)) : rules (pooled S r) corrupt asked g pk =
    (rules S corrupt asked g fun i => (pk i).1).within fun i x => x ∈ Set.range (pk i).2 := by
  simp only [rules, Rules.within]
  congr 1 <;> funext i k x
  · split_ifs <;> rfl
  · funext a; split_ifs; exacts [fixed_map .., rfl]
theorem keys_pooled : fixed g (each n fun _ => (pooled S r).keygen) = (fixed g (each n fun _ => S.keygen)).bind fun k =>
    (unif (Fin n → Fin r → S.In)).map fun u i => (((k i).1, u i), (k i).2) := by
  simp only [fixed_each, fixed_seq, fixed_sample, fixed_pure, unif_pi (α := Fin r → S.In), ← Subgaussian.pi_eq_each, Subgaussian.pi_bind]
  congr 1; funext k
  simp only [Subgaussian.pi_pure]; rfl
/-- Requests inside the pools go on, and the others are refused. -/
def refuse (M : Fin n → In → Prop) : (c : Q ⊕ Ask n In Aux Out) →
    Prog (Q ⊕ Ask n In Aux Out) (Two R (Handed Out Proof Leak SK)) (Two R (Handed Out Proof (Option Leak) SK) c)
  | .inl x => left (call x)
  | .inr (.output c) => if M c.1 c.2 then right (call (R := Handed Out Proof Leak SK) (.output c)) else pure none
  | .inr (.act (.prove i x a)) => if M i x then
      (fun y => (y.1, some y.2)) <$> right (call (R := Handed Out Proof Leak SK) (.act (.prove i x a))) else pure (none, none)
  | .inr (.act (.corrupt i)) => right (call (R := Handed Out Proof Leak SK) (.act (.corrupt i)))
  | .inr (.peek (.inl (.inl p))) => p.elim
  | .inr (.peek (.inl (.inr c))) => if M c.1 c.2 then right (call (R := Handed Out Proof Leak SK) (.peek (.inl (.inr c)))) else pure false
  | .inr (.peek (.inr c)) => if M c.2.1.1 c.2.1.2 then right (call (R := Handed Out Proof Leak SK) (.peek (.inr c))) else pure false
theorem refused (ρ : Rules n In Aux Out Proof Leak SK) (M) (T : Option ((Fin n × In) × Out) → Prop) (p) (s) :
    mean (lawWith ((ρ.within M).host g) p s) (fun y => ind ((ρ.within M).Wins y ∧ T y.1)) ≤
      mean (lawWith (ρ.host g) (p.via (refuse M)) s) fun y => ind (ρ.Wins y ∧ T y.1) := by
  rw [lawWith_via]
  refine mean_rel' (fun s t => s.1 = t.1 ∧ (∀ e, M e.1 e.2 → (Hit s.2.1 e ↔ Hit t.2.1 e)) ∧ ∀ e, Hit t.2.2 e → Hit s.2.2 e)
    ?_ ?_ p ⟨rfl, fun _ _ => .rfl, fun _ => id⟩
  · rintro c ⟨κ, o, l⟩ ⟨_, o', l'⟩ F F' ⟨rfl, h₁, h₂⟩ hF
    dsimp only at h₁ h₂
    rcases c with x | e | (⟨i, x, a⟩ | i) | (p | e) | c
    · simp only [refuse, left, via_call, lawWith_call, Rules.host, mean_pure]; exact hF _ _ _ ⟨rfl, h₁, h₂⟩
    · by_cases m : M e.1 e.2 <;> simp only [refuse, right, via_call, lawWith_call, lawWith_pure, Rules.host, Rules.answer, Rules.at,
        Rules.within, mean_pure, m, if_true, if_false] <;> refine hF _ _ _ ⟨rfl, h₁, fun e => ?_⟩ <;> simp only [hit_cons]
      exacts [Or.imp_right (h₂ e), fun h => .inr (h₂ e h)]
    · by_cases m : M i x <;> simp only [refuse, right, via_call, lawWith_call, lawWith_pure, mean_lawWith_map, Rules.host, Rules.answer,
        Rules.within, mean_pure, mean_map, m, if_true, if_false]
      · exact mean_mono _ fun y _ => hF _ _ _ ⟨rfl, fun e he => by simp only [hit_note, h₁ e he], fun e => by
          simp only [hit_note]; exact Or.imp_right (h₂ e)⟩
      · refine hF _ _ _ ⟨update_eq_self .., fun e he => ?_, fun e h => hit_note.2 (.inr (h₂ e h))⟩
        refine hit_note.trans ((or_iff_right ?_).trans (h₁ e he))
        rintro ⟨-, h | h⟩ <;> simp only [Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false] at h
        exact m (h.1 ▸ h.2 ▸ he)
    · simp only [refuse, right, via_call, lawWith_call, Rules.host, Rules.answer, Rules.within, mean_pure]
      exact hF _ _ _ ⟨rfl, fun e he => by simp only [hit_note, h₁ e he], fun e => by simp only [hit_note]; exact Or.imp_right (h₂ e)⟩
    · exact p.elim
    · by_cases m : M e.1 e.2 <;> simp only [refuse, right, via_call, lawWith_call, lawWith_pure, Rules.host, Rules.answer, Rules.at,
        Rules.within, mean_pure, m, if_true, if_false] <;> exact hF _ _ _ ⟨rfl, h₁, h₂⟩
    · by_cases m : M c.2.1.1 c.2.1.2 <;> simp only [refuse, right, via_call, lawWith_call, lawWith_pure, Rules.host, Rules.answer, Rules.at,
        Rules.within, mean_pure, m, if_true, if_false]
      · simp only [h₁ _ m]; exact hF _ _ _ ⟨rfl, h₁, h₂⟩
      · simp only [reduceCtorEq, false_and, decide_false]; exact hF _ _ _ ⟨rfl, h₁, h₂⟩
  · rintro a ⟨κ, o, l⟩ ⟨_, o', l'⟩ ⟨rfl, -, h₂⟩
    refine ind_mono (And.imp_left fun ⟨e, he, h, v⟩ => ⟨e, he, fun u => h (h₂ _ u), ?_⟩)
    simp only [Rules.at, Rules.within] at v ⊢
    split_ifs at v; exact v
theorem within_wins {ρ : Rules n In Aux Out Proof Leak SK} {M y} (h : (ρ.within M).Wins y) : ∃ i x, M i x ∧ y.1.map (·.1) = some (i, x) := by
  obtain ⟨e, he, -, v⟩ := h
  simp only [Rules.at, Rules.within] at v
  split_ifs at v with m
  exact ⟨_, _, m, by rw [Option.mem_def.1 he]; rfl⟩
variable {plain : ∀ pk k u, NoDraw (S.eval pk k u)}
theorem mean_game (T : Option ((Fin n × S.In) × S.Out) → Prop) (B : (Sys n plain corrupt asked).Player _) :
    mean (fixed g (((Sys n plain corrupt asked).game fun a s => (· ∧ T a) <$> guesses (scheme.valued S (S.lasting n corrupt asked) plain) true a s).run B ())) ind =
    mean (fixed g (each n fun _ => S.keygen)) fun k => mean (lawWith ((rules S corrupt asked g fun i => (k i).1).host g) (B fun i => (k i).1) (opening k))
      fun y => ind ((rules S corrupt asked g fun i => (k i).1).Wins y ∧ T y.1) := by
  rw [game_run, fixed_seq, mean_bind]; exact mean_congr _ fun k _ => mean_run g T _ k
theorem mean_game' (B : (Sys n plain corrupt asked).Player _) :
    mean (fixed g (((Sys n plain corrupt asked).game (guesses (scheme.valued S (S.lasting n corrupt asked) plain) true)).run B ())) ind =
    mean (fixed g (each n fun _ => S.keygen)) fun k => mean (lawWith ((rules S corrupt asked g fun i => (k i).1).host g) (B fun i => (k i).1) (opening k))
      fun y => ind ((rules S corrupt asked g fun i => (k i).1).Wins y) := by
  simpa only [and_true, id_map'] using mean_game g (fun _ => True) B
theorem hidden [NeZero n] [NeZero r] {E : Env Q R} (hE : Tabled E all) (B) :
    (probed (poolValues S n r plain corrupt asked) true).chance E (guesses (poolValues S n r plain corrupt asked) true) B ≤
      n * r * target S n plain corrupt asked E (hide S n r plain corrupt asked B) := by
  have key (g) := calc
    mean (fixed g (((probed (poolValues S n r plain corrupt asked) true).game (guesses (poolValues S n r plain corrupt asked) true)).run B ())) ind
      = _ := mean_game' (S := pooled S r) g B
    _ ≤ mean (fixed g (each n fun _ => S.keygen)) fun k => ∑ c : Fin n × Fin r, mean (unif (Fin n → Fin r → S.In)) fun u =>
        mean (lawWith ((rules S corrupt asked g fun i => (k i).1).host g) ((B fun i => ((k i).1, u i)).via (refuse fun i x => x ∈ Set.range (u i)))
          (opening k)) fun y => ind ((rules S corrupt asked g fun i => (k i).1).Wins y ∧ y.1.map (·.1) = some (c.1, u c.1 c.2)) := by
      rw [keys_pooled, mean_bind]
      refine mean_mono _ fun k _ => ?_
      rw [mean_map, ← mean_sum]
      refine mean_mono _ fun u _ => le_trans ?_ (Finset.sum_le_sum fun c _ => refused g _ _ (fun a => a.map Prod.fst = some (c.1, u c.1 c.2)) _ _)
      rw [← mean_sum, rules_pooled]
      refine mean_mono _ fun y _ => le_trans (ind_mono fun h => ?_) (ind_exists_mem_le _ _)
      obtain ⟨i, _, ⟨j, rfl⟩, e⟩ := within_wins h
      exact ⟨(i, j), Finset.mem_univ _, h, e⟩
    _ = mean (fixed g (sample (unif (Fin n × S.In)) >>= fun e => ((probed _ true).game fun a s =>
        (· ∧ a.map (·.1) = some e) <$> guesses (ownValues S n plain corrupt asked) true a s).run (hide S n r plain corrupt asked B e) ()))
        fun a => ENNReal.ofReal (n * r) * ind a := by
      have e (k e) : hide S n r plain corrupt asked B e k = sample (unif (Fin n → Fin r → S.In)) >>= fun u => sample (unif (Fin r)) >>= fun j =>
          (B fun i => (k i, update u e.1 (update (u e.1) j e.2) i)).via (refuse fun i x => x ∈ Set.range (update u e.1 (update (u e.1) j e.2) i)) := by
        refine bind_congr fun u => bind_congr fun j => congrArg (Prog.via · _) (funext ?_)
        rintro (x | e | (⟨i, x, a⟩ | i) | (p | e) | c)
        exacts [rfl, ite_inst .., ite_inst .., rfl, p.elim,
          ite_inst .., ite_inst ..]
      rw [mean_mul, fixed_seq, fixed_sample, mean_bind]
      rw [mean_congr _ fun a _ => mean_game g (fun b => b.map (·.1) = some a) _]
      simp only [e, mean_lawWith_sample_seq]
      rw [mean_comm, ← mean_mul]
      refine mean_congr _ fun k _ => ?_
      exact mean_hidden fun e u => mean (lawWith ((rules S corrupt asked g fun i => (k i).1).host g) ((B fun i => ((k i).1, u i)).via
        (refuse fun i x => x ∈ Set.range (u i))) (opening k)) fun y => ind ((rules S corrupt asked g fun i => (k i).1).Wins y ∧ y.1.map (·.1) = some e)
  have := mix_le (c := 0) (p'' := pure ()) (φ'' := fun _ => 0) hE fun g => (key g).trans (le_self_add.trans le_self_add)
  rw [mean_mul, mean_const, mean_ind_true, mean_ind_true, add_zero] at this
  exact (E.pr_le_of_law E (e := 0) (by positivity) le_rfl (this.trans_eq (by rw [ENNReal.ofReal_zero]))).trans_eq (add_zero _)
end Vrf.Qrom.Normal.Rows
