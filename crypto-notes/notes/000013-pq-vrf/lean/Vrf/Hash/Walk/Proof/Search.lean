import Vrf.Hash.Walk.Proof.Odds
import Vrf.Hash.Walk.Proof.Secrecy
/-! Plain search: its counts, its run, and its advantage. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Function Vrf.Core Vrf.Tape
open scoped ENNReal
variable {X Msg : Type} {s : Shape} {Q n : ℕ}
section
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M']
  {H : Point s.k (Key s) Msg → M Node} {proof : Msg → M (Proof s)} {value : Msg → M (Option Node)}
theorem cost_search (C : Cost M) {a b : ℕ} (h : ∀ p, C.le (H p) a) (hp : ∀ m, C.le (proof m) b) (hv : ∀ m, C.le (value m) 0)
    (pk) (x : Fin Q ⊕ Fin n → Msg) : C.le (search s H proof value pk x) (Q * (b + s.k * a) + n * (s.k * a + a)) := by
  refine C.bind (C.each fun _ => C.bind (hp _) fun _ => C.each fun _ => C.map _ (C.map _ (h _))) fun seen =>
    C.bind_pure (C.each fun i => C.bind (b := 0) (C.bind ?_ fun _ => h _) fun _ => C.map _ (hv _))
  have all (j hj) : C.le (meets s (knowing s H seen) 0 pk (x (.inr i)) j hj) (j * a) := by
    induction j with
    | zero => exact C.mono (C.pure _) (Nat.zero_le _)
    | succ j ih =>
      exact C.mono (C.bind (ih _) fun _ => C.map _ (C.bind (a := a) (b := 0) (C.map _ (h _)) fun _ => C.map _ (C.pure _)))
        (by rw [Nat.succ_mul]; omega)
  exact all ..
theorem sim_search (S : Sim M M') {H' : Point s.k (Key s) Msg → M' Node} {proof' value'} (h : ∀ p, S.rel (H p) (H' p)) (pk)
    (x : Fin Q ⊕ Fin n → Msg) (hp : ∀ a, S.rel (proof (x (.inl a))) (proof' (x (.inl a))))
    (hv : ∀ i, S.rel (value (x (.inr i))) (value' (x (.inr i)))) :
    S.rel (search s H proof value pk x) (search s H' proof' value' pk x) :=
  S.bind (S.each fun _ => S.bind (hp _) fun _ => S.each fun _ => S.map _ (sim_index s S h ..)) fun _ =>
    S.bind (S.each fun _ => S.bind (sim_eval s S (fun p => by cases p <;> first | exact h _ | exact S.pure _) ..) fun _ =>
      S.map _ (hv _)) fun _ => S.pure _
end

variable (e : Point s.k (Key s) Msg ↪ X) (x : Fin Q ⊕ Fin n ↪ Msg)
theorem searches_limits : Limits s e (Q * s.k + n * (s.k + 1)) Q (searches s e x) := fun pk => by
  have key (o : Call e → Bool) (a b : ℕ) (h₁ : ∀ y, (o (.inl y)).toNat ≤ a) (h₂ : ∀ c, (o (.inr (.inl c))).toNat ≤ b)
      (h₃ : ∀ c, (o (.inr (.inr c))).toNat ≤ 0) : Law.Calls o (searches s e x pk) (Q * (b + s.k * a) + n * (s.k * a + a)) := by
    apply cost_search (Cost.calls (owner s e).Tests o)
    exacts [fun _ => ⟨h₁ _, fun _ => trivial⟩, fun _ => Cost.map _ _ ⟨h₂ _, fun _ => trivial⟩, fun _ => ⟨h₃ _, fun _ => trivial⟩]
  exact ⟨Law.calls_mono (key _ 1 0 (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl) (by simp),
    Law.calls_mono (key _ 0 1 (fun _ => le_rfl) (fun _ => Bool.toNat_le _) fun _ => le_rfl) (by simp)⟩

/-- A run that hashes, asks for proofs of the first inputs, and is challenged on the others. -/
def Apart (l : Record e) : Prop := ∀ c ∈ l, (∃ y, c.1 = .inl y) ∨ (∃ a, c.1 = .inr (.inl (.act (.prove 0 (x (.inl a)) ())))) ∨
  ∃ i, c.1 = .inr (.inr (0, x (.inr i)))
def apart (h : Host (owner s e).Tests) : Sim (Prog (Call e) (owner s e).Tests) Id where
  rel p a := ∀ l, Apart e x l → ∃ l', Apart e x l' ∧ run h p l = .pure (a, l')
  pure _ l q := ⟨l, q, rfl⟩
  bind := fun {_ _ p a f _} u v l q => by
    obtain ⟨l', q', u⟩ := u l q
    obtain ⟨l'', q'', v⟩ := v a l' q'
    exact ⟨l'', q'', by rw [run, lawWith_seq, show lawWith _ p l = _ from u, PMF.pure_bind]; exact v⟩
theorem Apart.fresh {l : Record e} (q : Apart e x l) : ∀ c ∈ asked e l, System.Fresh (log e l) c := by
  have : (∀ c ∈ asked e l, ∃ i, c = (0, x (.inr i))) ∧ ∀ c ∈ log e l, ∃ a, c.1 = .act (.prove 0 (x (.inl a)) ()) := by
    induction l with
    | nil => exact ⟨nofun, nofun⟩
    | cons c l ih =>
      have ih := ih fun y hy => q y (List.mem_cons_of_mem _ hy)
      obtain ⟨c, r⟩ := c
      rcases q _ List.mem_cons_self with ⟨y, rfl⟩ | ⟨a, rfl⟩ | ⟨i, rfl⟩
      exacts [ih, ⟨ih.1, fun c hc => (List.mem_cons.1 hc).elim (fun u => ⟨a, u ▸ rfl⟩) (ih.2 c)⟩,
        ⟨fun c hc => hc.elim (⟨i, ·⟩) (ih.1 c), ih.2⟩]
  have act {c u} (h : (c, u) ∈ System.acts (log e l)) : ∃ a, c = .prove 0 (x (.inl a)) () := by
    obtain ⟨⟨c, r⟩, hc, h⟩ := List.mem_filterMap.1 h
    obtain ⟨a, rfl⟩ := this.2 _ hc
    cases h; exact ⟨a, rfl⟩
  intro c hc
  obtain ⟨i, rfl⟩ := this.1 c hc
  refine ⟨?_, fun r h => by obtain ⟨_, a⟩ := this.2 _ h; cases a⟩
  rintro ⟨l', u, ⟨l'', v, -⟩ | ⟨m, a, v, w | h⟩⟩
  · obtain ⟨_, a⟩ := act (u.subset (v.subset List.mem_cons_self)); cases a
  · obtain ⟨_, a⟩ := act (u.subset v); cases a; cases x.injective w
  · exact h

variable (ω : World s X Msg)
/-- The indices and secrets of the proved inputs, and the value that trial i computes. -/
def exposed (a : Fin Q) (j : Fin s.k) : s.Idx × Half := (ω.idx (x (.inl a)) j, ω.met (x (.inl a)) j)
def tried (i : Fin n) : Node := eval (M := Id) s (knowing s (ω.H e) (exposed x ω)) 0 (ω.pk e) (x (.inr i))
theorem run_searches (U b) : mean (run (real e ω U b) (searches s e x fun _ => ω.pk e) []) (verdict e) =
    ind (∃ i, (if b then ω.O (x (.inr i)) else U (0, x (.inr i))) = tried e x ω i) := by
  let S := apart e x (real e ω U b)
  have one (c : Call e) (r) (hr : ∀ l, real e ω U b l c = r) (hc : (∃ y, c = .inl y) ∨
      (∃ a, c = .inr (.inl (.act (.prove 0 (x (.inl a)) ())))) ∨ ∃ i, c = .inr (.inr (0, x (.inr i)))) :
      S.rel (call (R := (owner s e).Tests) c) r := fun l q =>
    ⟨_, fun y hy => (List.mem_cons.1 hy).elim (fun u => u ▸ hc) (q y), by rw [call, run_ask, hr]; rfl⟩
  obtain ⟨l, q, u⟩ := sim_search S (value := fun m => call (R := (owner s e).Tests) (.inr (.inr (0, m)))) 
    (proof := fun m => (·.1.getD fun _ => (0, [])) <$> call (R := (owner s e).Tests) (.inr (.inl (.act (.prove 0 m ())))))
    (H' := ω.H e) (proof' := ω.proof e) (value' := fun m => some (if b then ω.O m else U (0, m)))
    (fun p => one _ _ (fun _ => rfl) (.inl ⟨_, rfl⟩)) (ω.pk e) x
    (fun a => S.map (fun r : Option (Proof s) × Unit => r.1.getD fun _ => (0, []))
      (one (.inr (.inl (.act (.prove 0 (x (.inl a)) ())))) (some (ω.proof e _), ()) (fun _ => rfl) (.inr (.inl ⟨a, rfl⟩))))
    (fun i => one (.inr (.inr (0, x (.inr i)))) _ (fun _ => rfl) (.inr (.inr ⟨i, rfl⟩))) [] nofun
  rw [show run _ (searches s e x fun _ => ω.pk e) [] = _ from u, mean_pure]
  refine ind_congr ((and_iff_left q.fresh).trans ?_)
  have : (fun a j => (indexI s (ω.H e) (ω.pk e) (x (.inl a)) j (before (ω.met (x (.inl a))) j), ω.met (x (.inl a)) j)) = exposed x ω :=
    funext₂ fun a j => Prod.ext (ω.index_eq ..) rfl
  simp only [search, each_id]
  exact exists_congr fun i => by rw [tried, ← this]; exact Option.some_inj
theorem tried_eq {i} (h : ∀ j, ∃ a, ω.idx (x (.inl a)) j = ω.idx (x (.inr i)) j) : ω.O (x (.inr i)) = tried e x ω i := by
  have : metI s (knowing (M := Id) s (ω.H e) (exposed x ω)) 0 (ω.pk e) (x (.inr i)) = ω.met (x (.inr i)) := by
    refine meets_eq s _ _ _ _ _ (fun j => ?_) _ _
    rw [show indexI s (knowing (M := Id) s (ω.H e) (exposed x ω)) _ _ j _ = _ from ω.index_eq e _ j]
    obtain ⟨a, ha⟩ := h j
    have w : ∃ u : Fin Q × Fin s.k, addr s u.2 (exposed x ω u.1 u.2).1 = addr s j (ω.idx (x (.inr i)) j) := ⟨(a, j), congrArg _ ha⟩
    have v := addr_pair s (c := (_, _)) (c' := (_, _)) w.choose_spec
    refine Eq.trans ?_ (congrArg (cut 16 ·) (dif_pos w)).symm
    exact funext fun t => (congrArg (fun c => (cut 16 (ω.S c) : Half) t) v.symm).trans (Fin.append_left _ _ t).symm
  show _ = ω.H e (.output _ _ (metI s _ _ _ _))
  rw [this]; exact (ω.hash_pt e (.inr (.inr _))).symm

theorem mean_indices [Fintype Msg] {k : ℕ} {Y Z : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z] {f : Y → Z}
    (hf : (unif Y).map f = unif Z) (F : (Fin k → Fin Q → Z) → (Fin n → Fin k → Z) → ℝ≥0∞) :
    mean (unif (Fin k × Msg → Y)) (fun I => F (fun j a => f (I (j, x (.inl a)))) fun i j => f (I (j, x (.inr i)))) =
      mean (unif _) fun b => mean (unif _) (F b) := by
  let p : (Fin k × Fin Q) ⊕ (Fin n × Fin k) → Fin k × Msg := Sum.elim (fun c => (c.1, x (.inl c.2))) fun c => (c.2, x (.inr c.1))
  have inj : Injective p := by
    rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) h <;> obtain ⟨a, b⟩ := Prod.mk.inj h <;> cases x.injective b <;> cases a <;> rfl
  rw [mean_program (fun _ _ => p) (fun _ => p) (fun _ _ => inj) fun _ _ => rfl]
  simp only [show ∀ (v : _ → Y) I j a, extend p v I (j, x (.inl a)) = v (Sum.inl (j, a)) from fun v I j a => inj.extend_apply v I (.inl (j, a)),
    show ∀ (v : _ → Y) I j i, extend p v I (j, x (.inr i)) = v (Sum.inr (i, j)) from fun v I j i => inj.extend_apply v I (.inr (i, j)), mean_const]
  refine (mean_comp hf fun v => F (fun j a => v (Sum.inl (j, a))) fun i j => v (Sum.inr (i, j))).trans ?_
  exact (mean_unif_congr ((Equiv.sumArrowEquivProdArrow _ _ Z).trans ((Equiv.curry (Fin k) (Fin Q) _).prodCongr
    (Equiv.curry (Fin n) (Fin k) _))) fun u => F u.1 u.2).trans (mean_unif_prod _)

theorem plainSearch : PlainSearch := fun X Msg _ s e Q n x hk => by
  refine ⟨searches_limits e x, le_trans ?_ (le_abs_self _)⟩
  have := Fintype.ofFinite X
  have := finiteMsg e
  have no : (rom X).law (((owner s e).test (μ e) false).run (searches s e x) ()) True ≤ n * (2 ^ 256)⁻¹ := by
    rw [test_eq]; simp only [run_searches e x]
    unfold whole; iterate 7 refine mean_le _ fun _ _ => ?_
    refine le_trans (mean_mono _ fun _ _ => ind_mono fun ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h⟩) ((mean_ind_exists_le ..).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
    rw [mean_update (0, x (.inr i))]
    simp only [Bool.false_eq_true, if_false, update_self, mean_const, mean_ind_eq, unif_apply]
    simp; norm_num
  have yes : n * (1 - ((2 ^ s.h - 1 : ℕ) / (2 ^ s.h : ℕ) : ℝ≥0∞) ^ Q) ^ s.k ≤ (1 + n * (Q / (2 ^ s.h : ℕ)) ^ s.k) *
      (rom X).law (((owner s e).test (μ e) true).run (searches s e x) ()) True := by
    rw [test_eq]
    refine (odds s.k n).trans (mul_le_mul_right (le_trans ?_ (whole_mono e
      (F := fun ω _ => ind (∃ i, ∀ j, ∃ a, ω.idx (x (.inl a)) j = ω.idx (x (.inr i)) j)) fun ω U => ?_)) _)
    · unfold whole; iterate 5 refine le_mean _ fun _ _ => ?_
      simp only [mean_const, World.idx]
      exact (mean_indices x (pos_unif s hk) fun b u => ind (∃ i, ∀ j, ∃ a, b j a = u i j)).ge
    · rw [run_searches]; exact ind_mono fun ⟨i, h⟩ => ⟨i, tried_eq e x ω h⟩
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (PMF.apply_ne_top _ _)) yes
  have b := ENNReal.toReal_mono (by finiteness) no
  have t : (0 : ℝ) < 2 ^ s.h := by positivity
  have u : ((2 ^ s.h - 1 : ℕ) / (2 ^ s.h : ℕ) : ℝ≥0∞) ^ Q ≤ 1 := mean_misses Q (0 : s.Idx) ▸ mean_ind_le_one _ _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_sub_of_le u ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top (show (n * (Q / (2 ^ s.h : ℕ)) ^ s.k : ℝ≥0∞) ≠ ⊤ by finiteness), ENNReal.toReal_one,
    ENNReal.toReal_div, Nat.cast_pred (Nat.two_pow_pos _), ENNReal.toReal_inv, ENNReal.toReal_ofNat] at a b
  refine sub_le_sub ?_ (b.trans_eq (div_eq_mul_inv ..).symm)
  rw [div_le_iff₀' (by positivity), one_query, one_sub_div (by positivity)]
  exact_mod_cast a
end Vrf.Hash.Walk
