import CheatingProver.Barrier
/-! Fiat-Shamir proofs of a preimage under an injective linear map, as inputs. With a rerandomizer that
vouches for its input the hypotheses of Theorem 1 hold. With one that passes its input on, the cheater fails. -/
open scoped ENNReal Classical
namespace RerandBarriers
noncomputable section
variable {K W G Out : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Fintype W]
  [AddCommGroup G] [Module K G] [Fintype G] (φ : W →ₗ[K] G) (μ : PMF W)

/-- Accept (a, z) if φ z = a + H(a) x. -/
def check (x : G) (o : G × W) : Alg G K Bool := .ask o.1 fun c => .ret (decide (φ o.2 = o.1 + c • x))
def schnorr (pubs : G → Pubs G K (G × W) Out) : Scheme G K Unit G W (G × W) Out where
  setup := PMF.pure ()
  inst := μ.map fun w => (φ w, w)
  prove _ _ w := .samp (U W) fun r => .ask (φ r) fun c => .ret (φ r, r + c • w)
  pubs _ := pubs
  sim _ x := .samp (U K) fun c => .samp (U W) fun z =>
    .ret ((φ z - c • x, z), fun a => if a = φ z - c • x then some c else none)
/-- For a valid input the output is the oracle's value at the statement, a point common to all proofs of it. -/
def vouch (x : G) : Pubs G K (G × W) (Option K) where
  cin := check φ x
  rer o := (check φ x o).bind fun b => if b then .ask x fun y => .ret (some y) else .ret none
  cout o' := .ask x fun y => .ret (decide (o' = some y))
/-- The output is the input. -/
def passOn (x : G) : Pubs G K (G × W) (G × W) := ⟨check φ x, .ret, check φ x⟩

theorem shift (d : W) (f : W → ℝ≥0∞) : Ex (U W) (fun r => f (r + d)) = Ex (U W) f := by
  rw [Ex_U, Ex_U, ← Equiv.sum_comp (Equiv.addRight d) f]; rfl
theorem upd (a : G) (h : (G → K) → ℝ≥0∞) :
    (Ex (U (G → K)) fun F => Ex (U K) fun c => h (Function.update F a c)) = Ex (U (G → K)) h := by
  let e : (G → K) × K ≃ (G → K) × K := Function.Involutive.toPerm
    (fun z => (Function.update z.1 a z.2, z.1 a)) fun z => by simp
  have two : ∀ g : (G → K) → K → ℝ≥0∞, (Ex (U (G → K)) fun O => Ex (U K) (g O)) =
      (∑ z : (G → K) × K, g z.1 z.2) / Fintype.card K / Fintype.card (G → K) := fun g => by
    simp only [Ex_U, div_eq_mul_inv, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Ex_congr (f := h) (g := fun O => Ex (U K) fun _ => h O) fun O => by simp, two, two, ← e.sum_comp fun z => h z.1]
  rfl
/-- The simulator, seen from the witness: a uniform first message and a uniform programmed value. -/
theorem sim_eq (pubs : G → Pubs G K (G × W) Out) (w : W) (H f) : Ex (simulated ((schnorr φ μ pubs).sim () (φ w)) H) f =
    Ex (U W) fun r => Ex (U K) fun c => f ((φ r, r + c • w), Function.update H (φ r) c) := by
  simp only [simulated, schnorr, Ex_map, val_samp, val_ret]
  rw [Ex_comm (U W)]
  refine Ex_congr fun c => (shift (c • w) _).symm.trans (Ex_congr fun r => ?_)
  have : φ (r + c • w) - c • φ w = φ r := by simp
  simp only [this]
  congr 2
  funext a; by_cases e : a = φ r <;> simp [atop, e]
theorem in_set (hφ : Function.Injective φ) (S : Finset G) : Ex (U W) (fun r => ind (φ r ∈ S)) ≤ S.card / Fintype.card W := by
  rw [Ex_U]; gcongr
  have : (Finset.univ.filter fun r => φ r ∈ S).card ≤ S.card :=
    Finset.card_le_card_of_injOn φ (fun r hr => by simpa using hr) hφ.injOn
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 this)
  rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun r _ => by unfold ind; congr

/-- Adaptive zero knowledge, with error q / |W|. -/
theorem schnorr_zk (hφ : Function.Injective φ) (pubs : G → Pubs G K (G × W) Out) (q : ℕ) :
    (schnorr φ μ pubs).ZeroKnowledge q (q / Fintype.card W) := by
  rintro D ⟨p, p', hp, hb, -⟩
  let g := fun w z r (O : G → K) => Pr (D.after z (φ r, r + O (φ r) • w)) O true
  have g1 : ∀ w z r O, g w z r O ≤ 1 := fun _ _ _ _ => Ex_le fun _ => ind_le _
  have a : (schnorr φ μ pubs).zk D false = Ex μ fun w => Ex (U (G → K)) fun O => Ex ((D.before () (φ w) w).run O) fun z =>
      Ex (U W) fun r => Ex (U (G → K)) fun F => g w z.1 r (pw z.2 O F) := by
    simp only [Scheme.zk, Scheme.mean, schnorr, Ex_pure, Ex_map, real, val_samp, val_ask, val_ret, Bool.false_eq_true, if_false]
    refine Ex_congr fun w => ?_
    simp only [val_run _ (D.before _ _ _)]
    refine (resample (loc_run (D.before () (φ w) w)) fun z O => Ex (U W) fun r => g w z.1 r O).trans ?_
    exact Ex_congr fun O => Ex_congr fun z => Ex_comm _ _ _
  have b : (schnorr φ μ pubs).zk D true = Ex μ fun w => Ex (U (G → K)) fun O => Ex ((D.before () (φ w) w).run O) fun z =>
      Ex (U W) fun r => Ex (U (G → K)) fun F => Ex (U K) fun c => g w z.1 r (Function.update (pw z.2 O F) (φ r) c) := by
    simp only [Scheme.zk, Scheme.mean, if_true]
    rw [show (schnorr φ μ pubs).setup = PMF.pure () from rfl, show (schnorr φ μ pubs).inst = μ.map fun w => (φ w, w) from rfl]
    simp only [Ex_pure, Ex_map, sim_eq]
    refine Ex_congr fun w => ?_
    simp only [val_run _ (D.before _ _ _)]
    refine Eq.trans ?_ ((resample (loc_run (D.before () (φ w) w)) fun z O => Ex (U W) fun r => Ex (U K) fun c =>
      g w z.1 r (Function.update O (φ r) c)).trans (Ex_congr fun O => Ex_congr fun z => Ex_comm _ _ _))
    simp [g]
  have c : ∀ w z r O (S : Finset G), φ r ∉ S → (Ex (U (G → K)) fun F => g w z r (pw S O F)) =
      Ex (U (G → K)) fun F => Ex (U K) fun c => g w z r (Function.update (pw S O F) (φ r) c) := fun w z r O S h => by
    rw [← upd (φ r)]
    refine Ex_congr fun F => Ex_congr fun c => congrArg _ (funext fun x => ?_)
    by_cases e : x = φ r
    · simp [pw, e, h]
    · simp [pw, e]
  have d : ∀ (u v : W → D.σ × Finset G → (G → K) → W → ℝ≥0∞), (∀ w z O r, u w z O r ≤ 1) → (∀ w z O r, φ r ∉ z.2 → u w z O r = v w z O r) →
      (Ex μ fun w => Ex (U (G → K)) fun O => Ex ((D.before () (φ w) w).run O) fun z => Ex (U W) (u w z O)) ≤
      (Ex μ fun w => Ex (U (G → K)) fun O => Ex ((D.before () (φ w) w).run O) fun z => Ex (U W) (v w z O)) + q / Fintype.card W := by
    intro u v h1 h2
    rw [← Ex_const μ ((q : ℝ≥0∞) / _), ← Ex_add]; refine Ex_mono fun w => ?_
    rw [← Ex_const (U (G → K)) ((q : ℝ≥0∞) / _), ← Ex_add]; refine Ex_mono fun O => ?_
    rw [← Ex_const ((D.before () (φ w) w).run O) ((q : ℝ≥0∞) / _), ← Ex_add]; refine Ex_mono_on fun z hz => ?_
    refine le_trans ?_ (add_le_add le_rfl ((in_set φ hφ z.2).trans ?_))
    · rw [← Ex_add]; refine Ex_mono fun r => ?_
      by_cases e : φ r ∈ z.2
      · rw [ind_true e]; exact le_add_left (h1 _ _ _ _)
      · rw [h2 _ _ _ _ e]; exact le_self_add
    · gcongr; exact (Asks.card (hb _ _ _) O z hz).trans (by omega)
  rw [Close, a, b]
  exact ⟨d _ _ (fun _ _ _ _ => Ex_le fun _ => g1 _ _ _ _) fun w z O r h => c w z.1 r O z.2 h,
    d _ _ (fun _ _ _ _ => Ex_le fun _ => Ex_le fun _ => g1 _ _ _ _) fun w z O r h => (c w z.1 r O z.2 h).symm⟩

theorem vouch_bounds : (schnorr φ μ (vouch φ)).Bounds 1 4 := by
  have r : ∀ x o, ((vouch φ x).rer o).Asks 2 := fun x o => Asks.bind (p := 1) (q := 1) (fun _ => trivial) fun b => by
    cases b
    · trivial
    · exact fun _ => trivial
  exact ⟨fun _ _ _ _ _ _ => trivial, fun _ x o => Asks.bind (p := 1) (q := 3) (fun _ => trivial) fun _ =>
    Asks.bind (q := 1) (r x o) fun _ _ => trivial, fun _ x o => Asks.mono (r x o) (by norm_num), fun _ _ _ _ => trivial⟩
theorem passOn_bounds : (schnorr φ μ (passOn φ)).Bounds 1 2 :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
theorem vouch_gamma : (schnorr φ μ (vouch φ)).gamma = 0 := by
  simp [Scheme.gamma, Scheme.mean, schnorr, vouch, check, Pr, Pubs.pub, ind]
theorem passOn_gamma : (schnorr φ μ (passOn φ)).gamma = 0 := by
  simp [Scheme.gamma, Scheme.mean, schnorr, passOn, check, Pr, Pubs.pub, ind]
theorem vouch_unlinkable (q : ℕ) : (schnorr φ μ (vouch φ)).Unlinkable q 0 := by
  intro A _
  have : (schnorr φ μ (vouch φ)).link A false = (schnorr φ μ (vouch φ)).link A true := by
    refine Ex_congr fun c => Ex_congr fun O => ?_
    simp only [Pr, val_bind]
    refine Ex_congr fun z => ?_
    simp only [challenge, schnorr, vouch, check, val_bind, val_ask, val_ret]
    split_ifs with h <;> simp_all
  simp [Close, this]

variable (M N : ℕ) [NeZero M] [NeZero N]
/-- Theorem 1 applies to the vouching scheme. -/
theorem vouch_cheated (hφ : Function.Injective φ) (hN : 2 ≤ N) :
    1 ≤ (schnorr φ μ (vouch φ)).accept ((schnorr φ μ (vouch φ)).cheatS M N) + (5 / M + 1 / N) +
      M * ((((M * (N - 1) + 1) * 4 + 2 : ℕ) : ℝ≥0∞) / Fintype.card W) := by
  have := (no_witness _ M N (vouch_bounds φ μ) hN 0 _ (vouch_unlinkable φ μ _) (schnorr_zk φ μ hφ _ _)).2
  rw [vouch_gamma] at this
  convert this using 4 <;> norm_num
omit [NeZero M] [NeZero N] in
/-- There a prover that fixes its output without the oracle is accepted only by a guess. -/
theorem vouch_needs_oracle (o : G → PMF (Option K)) :
    (schnorr φ μ (vouch φ)).accept (fun _ x => .samp (o x) .ret) ≤ 1 / Fintype.card K := by
  refine Ex_le fun _ => Ex_le fun z => ?_
  simp only [Pr, schnorr, vouch, val_bind, val_samp, val_ret, val_ask]
  rw [Ex_comm]
  refine Ex_le fun a => ?_
  rw [← upd z.1]
  refine Ex_le fun F => ?_
  cases a with
  | none => simp [ind]
  | some y =>
    refine (Ex_mono (g := fun c => ind (c = y)) fun c => ind_mono fun h => by simpa [eq_comm] using h).trans ?_
    rw [Ex_point]; simp [U]
/-- When the output is the input, the cheater is accepted only if it guesses the oracle's value. -/
theorem passOn_resists (hφ : Function.Injective φ) (hμ : ∀ w ∈ μ.support, w ≠ 0) :
    (schnorr φ μ (passOn φ)).accept ((schnorr φ μ (passOn φ)).cheatS M N) ≤ 1 / Fintype.card K := by
  simp only [Scheme.accept, Scheme.mean]
  rw [show (schnorr φ μ (passOn φ)).setup = PMF.pure () from rfl, show (schnorr φ μ (passOn φ)).inst = μ.map fun w => (φ w, w) from rfl]
  simp only [Ex_pure, Ex_map]
  refine (Ex_mono_on fun w hw => Ex_le fun H => ?_).trans (Ex_const _ _).le
  simp only [Scheme.cheatS, cheat, body, final, Pr, val_bind, val_samp, val_patch, sim_eq]
  refine Ex_le fun j => Ex_le fun i => Ex_le fun k => Ex_le fun F => Ex_le fun r => ?_
  simp only [schnorr, passOn, check, val_ret, val_ask, Ex_const]
  have : ∀ c : K, ind (decide (φ (r + c • w) = φ r + H (φ r) • φ w) = true) ≤ ind (c = H (φ r)) := fun c => ind_mono fun h => by
    have x0 : φ w ≠ 0 := fun e => hμ w hw (hφ (by simpa using e))
    have : c • φ w = H (φ r) • φ w := by simpa using h
    exact smul_left_injective K x0 this
  refine (Ex_mono this).trans ?_
  rw [Ex_point]; simp [U]
/-- So passing the input on loses the unlinkability game, within the budget q*. -/
theorem passOn_linkable (hφ : Function.Injective φ) (hμ : ∀ w ∈ μ.support, w ≠ 0) (hN : 2 ≤ N) (ε : ℝ≥0∞)
    (h : (schnorr φ μ (passOn φ)).Unlinkable ((M * (N - 1) + 1) * 2 + 2) ε) :
    1 ≤ ε + 1 / Fintype.card K + (3 / M + 1 / N) + M * ((((M * (N - 1) + 1) * 2 + 2 : ℕ) : ℝ≥0∞) / Fintype.card W) := by
  have := (no_witness _ M N (passOn_bounds φ μ) hN ε _ h (schnorr_zk φ μ hφ _ _)).2
  rw [passOn_gamma] at this
  refine this.trans (add_le_add ((add_le_add (passOn_resists φ μ M N hφ hμ) le_rfl).trans (le_of_eq ?_)) le_rfl)
  norm_num; ring

/-- At the sizes of the first row of Section I, with 2^256 witnesses, the hypotheses of that row hold. -/
theorem vouch_first_row (hφ : Function.Injective φ) (hW : Fintype.card W = 2 ^ 256) :
    let s := schnorr φ μ (vouch φ)
    s.Bounds (2 ^ 22) (2 ^ 22) ∧ s.gamma ≤ 1 / 16 ∧ s.Unlinkable (2 ^ 73) (1 / 8) ∧ s.ZeroKnowledge (2 ^ 73) (1 / 2 ^ 29) := by
  have b := vouch_bounds φ μ
  refine ⟨⟨fun _ _ _ => Asks.mono (b.prove _ _ _) (by norm_num), fun _ _ _ => Asks.mono (b.pub _ _ _) (by norm_num),
    fun _ _ _ => Asks.mono (b.rer _ _ _) (by norm_num), fun _ _ _ => Asks.mono (b.cout _ _ _) (by norm_num)⟩,
    by simp [vouch_gamma], fun A h => ?_, fun D h => ?_⟩
  · exact (vouch_unlinkable φ μ _ A h).imp (·.trans (by gcongr; simp)) (·.trans (by gcongr; simp))
  · have e : ((2 ^ 73 : ℕ) : ℝ≥0∞) / Fintype.card W ≤ 1 / 2 ^ 29 := by
      rw [hW, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num
    exact (schnorr_zk φ μ hφ _ _ D h).imp (·.trans (by gcongr)) (·.trans (by gcongr))

/-- A scheme whose simulator makes inputs that fail the check. -/
def blunt : Scheme Unit Unit Unit Unit Unit Bool Bool :=
  ⟨PMF.pure (), PMF.pure ((), ()), fun _ _ _ => .ret true, fun _ _ => ⟨.ret, .ret, .ret⟩, fun _ _ => .ret (false, fun _ => none)⟩
/-- It is complete, its cheater is always rejected, and a tester with no queries wins the zero-knowledge game. -/
theorem blunt_fails : blunt.gamma = 0 ∧ blunt.accept (blunt.cheatS M N) = 0 ∧
    blunt.zk ⟨Unit, fun _ _ _ => .ret (), fun _ o => .ret o⟩ false = 1 ∧ blunt.zk ⟨Unit, fun _ _ _ => .ret (), fun _ o => .ret o⟩ true = 0 := by
  simp [Scheme.gamma, Scheme.accept, Scheme.zk, Scheme.mean, Scheme.cheatS, blunt, cheat, body, final, Pr, Pubs.pub,
    val_patch, real, simulated, ind]
end
end RerandBarriers
#print axioms RerandBarriers.schnorr_zk
#print axioms RerandBarriers.vouch_cheated
#print axioms RerandBarriers.vouch_needs_oracle
#print axioms RerandBarriers.vouch_first_row
#print axioms RerandBarriers.passOn_resists
#print axioms RerandBarriers.passOn_linkable
#print axioms RerandBarriers.blunt_fails
