import PayingToy.SealBoundedColumns
/-! The honest first oracle of a block proof of one level names the prover's table and no other, on every path of the verifier. -/
open Finset Module Classical Polynomial
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger Seal BlockRowFolds PolyMultLevels PolyMultLevels.Iop BlockRowFolds.BlockRowProofs
variable {K B Bk : Type} [Field K] [Fintype K] [Field B] [Fintype B] [Algebra B K] (n : ℕ)
/-- The verifier begins with a commitment and closes; its one oracle names φ only. -/
def Pins {Y : Type} (ι : IStage ℕ (List Bk) K Y) (Hon : (Y → K) → Prop) : Prop := ∀ cl φ, Hon φ →
  (∀ U, Closes ⊤ (fun c Us' => Us' = [U] ∧ c.1 ∧ c.2.1 φ = c.2.2) cl [U] false) → (∃ k, ι 0 cl = .commit k) ∧
  Closes ⊤ (fun o Us' => o.1 ∧ Thin n Us' ∧ ∃ U, Us' = [U] ∧ ∀ U', (∀ q < 2 ^ 32, U' q = U q) → IAll (fun o => ∀ φ', o.2 U' φ' → φ' = φ) (ι 0 cl)) (ι 0 cl) [] false
variable {n}
theorem Pins.mono {Y : Type} {ι : IStage ℕ (List Bk) K Y} {H H'} (h : Pins n ι H) (k : ∀ φ, H' φ → H φ) : Pins n ι H' :=
  fun cl φ z => h cl φ (k φ z)
theorem read_one (L : Last B K) (f : L.W × (Fin L.ν → Bool) → B[X]) (hf : ∀ j, (f j).degree < L.H) :
    ProjQuotientTest.readPart L.σ L.H ((1, fun i => L.σ.asm fun u => f (i, u)) : ProjQuotientTest.Vec B L.W) = some f := by
  have d : ProjQuotientTest.Delta L.σ (monic_one (R := B)) = 1 := by
    have : Subsingleton (AdjoinRoot (1 : B[X])) := Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_one)
    refine (Monic.natDegree_eq_zero (LinearMap.charpoly_monic _)).1 ?_
    rw [LinearMap.charpoly_natDegree]
    exact finrank_zero_of_subsingleton
  rw [ProjQuotientTest.readPart, dif_pos monic_one]
  refine congrArg some (funext fun j => ?_)
  rw [ProjQuotientTest.Ptil, d, map_one, one_mul, divByMonic_one, divByMonic_one, L.σ.cmp_asm]
  exact (modByMonic_eq_self_iff (monic_X_pow _)).2 (by rw [degree_X_pow]; exact hf j)
theorem pins_last (L : Last B K) (h2 : 2 ≤ L.c) (he : ∀ j g, L.ent j g = g.coeff j) (D As m ε₁ εζ εγ εq) (hA : L.d + 1 + 2 * m ≤ As) {Q : Type} [Fintype Q]
    [Nonempty Q] {t} (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ D) {pos} {rd : List Bk → _} (w : Writes' n pos rd fun _ => True) :
    Pins n (ilast L D As m ε₁ εζ εγ εq pts pos rd) fun φ => ∀ y : L.Words, y.1.1 ∉ Set.range L.idx → φ y = 0 := by
  intro cl T hon h
  refine ⟨⟨_, rfl⟩, ?_⟩
  have : Finite (Dual K (L.Words → K)) := Module.finite_of_finite K
  have := Fintype.ofFinite {c : Prop × Dual K (L.Words → K) × K // c.1 ∧ c.2.1 T = c.2.2}
  have z := L.ne.to_subtype
  let f : L.W × (Fin L.ν → Bool) → B[X] := fun i => ∑ j : Fin L.H, monomial j (L.θ.repr (T ((L.idx i.1.1, i.2), j)) i.1.2)
  have hf : ∀ i, (f i).degree < L.H := fun i => mem_degreeLT.1 (Submodule.sum_mem _ fun j _ => mem_degreeLT.2
    ((degree_monomial_le _ _).trans_lt (by exact_mod_cast j.2)))
  have hT : L.words (∑ r, Pi.single (L.idx r) fun u => PolyMultLevels.fold L.θ fun a => f ((r, a), u)) = T := by
    funext ⟨⟨b, u⟩, j⟩
    show L.ent j _ = _
    rw [he, Finset.sum_apply]
    by_cases hb : b ∈ Set.range L.idx
    · obtain ⟨r, rfl⟩ := hb
      rw [sum_eq_single r (fun r' _ h => Pi.single_eq_of_ne (fun e => h (L.idx.injective e).symm) _) (by simp),
        Pi.single_eq_same, PolyMultLevels.fold, finsetSum_coeff, ← L.θ.sum_repr (T _)]
      refine sum_congr rfl fun a _ => ?_
      simp [f, coeff_monomial, Fin.val_inj, Algebra.smul_def, mul_comm]
    · rw [hon _ hb, sum_eq_zero fun r _ => Pi.single_eq_of_ne (fun e => hb ⟨r, e.symm⟩) _]; simp
  let U0 : B → Fin L.w → K := fun x r => ∑ a, L.θ a * aeval (algebraMap B K x) (L.σ.asm fun u => f ((r, a), u))
  have k : ∀ s, ∃ v, Proto.Complete (fun o : Prop × ((L.Words → K) → Prop) => o.1) ((Proto.coin 0 {c : Prop × Dual K (L.Words → K) × K // c.1 ∧ c.2.1 T = c.2.2} fun c => .done c.1).bind fun c =>
      (cubeRounds L.R (fun b => c.2.1 ∘ₗ L.words ∘ₗ LinearMap.single K _ b) c.2.2).bind fun o =>
      (cubeRounds L.ν (fun u => o.2.1 ∘ₗ LinearMap.single K _ u) o.2.2).bind fun o' =>
      .send (degreeLT K L.H) fun h => .coin εζ L.Z fun ζ => .send ((Fin L.ν → Bool) → K) fun v' =>
      .coin εγ ((Fin L.p → K) × (Fin L.μ → K)) fun γ => .send (degreeLT B L.d) fun g => .coin εq Q fun q =>
      .done (c.1 ∧ o'.2.1 h = o'.2.2 ∧ ∑ u, eqw o'.1 u * v' u = h.1.eval ζ.1 ∧
        ∀ i, pts q i ∈ {x ∈ D | L.Pass U0 s v (fun r => eqw o.1 (L.idx r)) ζ v' γ g x}, fun _ => True)) := by
    choose g g1 g2 using BlockRowProofs.last_complete L h2 f hf
    refine fun s => ⟨_, fun c => (Proto.complete_bind (cubeRounds _ _ _) _).2 ((cube_ok _ (c.1.2.1 ∘ₗ L.words) _ ((congrArg c.1.2.1 hT).trans c.2.2)).mono fun o ho =>
      (Proto.complete_bind _ _).2 ((cube_ok _ o.2.1 _ ho).mono fun o' ho' =>
        ⟨⟨∑ u, eqw o'.1 u • ∑ r, eqw o.1 (L.idx r) • PolyMultLevels.fold L.θ fun a => f ((r, a), u),
          Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ =>
            Submodule.smul_mem _ _ (mem_degreeLT.2 (fold_deg _ fun a => hf _)))⟩, fun ζ => ⟨_, fun γ =>
          ⟨⟨g s (fun r => eqw o.1 (L.idx r)) ζ γ, mem_degreeLT.2 (g1 ..)⟩, fun q =>
            ⟨c.2.1, Eq.trans (congrArg _ ?_) ho', ?_, fun i => mem_filter.2 ⟨hp q i, g2 s _ ζ γ _⟩⟩⟩⟩⟩))⟩
    · refine sum_congr rfl fun u _ => congrArg _ (Eq.symm ?_)
      simp only [Finset.sum_apply, smul_sum, Pi.smul_apply]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by
        rw [sum_eq_single (L.idx r) (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
    · simp only [eval_finsetSum, eval_smul, smul_eq_mul, fold_eval]
  obtain ⟨U, ne, e⟩ := w.2 U0 fun _ => trivial
  have pin : ∀ U', (∀ q < 2 ^ 32, U' q = U q) → IAll (fun o => ∀ φ', o.2 U' φ' → φ' = T) (ilast L D As m ε₁ εζ εγ εq pts pos rd 0 cl) := fun U' u => by
    have e' : (fun x => rd (U' (pos x))) = U0 := funext fun x => by rw [u _ (w.1 x), e]
    intro _ _
    refine iall fun _ => iall fun _ => iall fun _ => ?_
    intro _ _ _ _ _ _
    refine iall fun _ => ?_
    rintro _ ⟨c, φ, χ, fr, rfl, s, x⟩
    let χ' : ProjQuotientTest.Vec B L.W := (1, fun i => L.σ.asm fun u => f (i, u))
    have s' : ∀ S, L.Solves (fun x => rd (U' (pos x))) m S χ' := fun S => by
      refine ⟨one_ne_zero, ?_, fun x _ i => ?_⟩
      · refine max_le (by simp [χ']) (Finset.sup_le fun i _ => ?_)
        have := L.σ.asm_deg fun u => hf (i, u)
        rw [← L.hk] at this
        have := natDegree_le_iff_degree_le.2 (show (L.σ.asm fun u => f (i, u)).degree ≤ L.d from Order.le_of_lt_succ this)
        exact (Nat.sub_eq_zero_of_le this).trans_le (Nat.zero_le _)
      · rw [e']
        simp only [χ', eval_one, one_mul, id, Last.rows, U0, aeval_algebraMap_apply_eq_algebraMap_eval, mul_comm (L.θ _), ← Algebra.smul_def,
          L.θ.repr_sum_self]
    have cr := BlockRowProofs.cross L (hA.trans c) s (s' _)
    have fr' : ProjQuotientTest.IsFrac χ' := ⟨monic_one, fun _ d _ => isUnit_of_dvd_one d⟩
    rw [ProjQuotientTest.frac_unique fr fr' (f := 1) (f' := φ.1) one_ne_zero (Prod.ext (mul_comm _ _) (funext fun i => mul_left_cancel₀ s.1
      (show χ.1 * (1 * φ.2 i) = χ.1 * (φ.1 * χ'.2 i) by linear_combination x i - φ.1 * cr i))), ← hT, Last.tab]
    refine congrArg _ (sum_congr rfl fun r _ => congrArg _ (funext fun u => ?_))
    rw [Last.pp, read_one L f hf]; rfl
  refine ⟨rfl, U, fun q => (ne q).1, ⟨⟨fun _ => (z.some, 0)⟩, le_top⟩, fun s => (k s).imp fun v k => Closes.bind (fun c _ x => ?_) _ (h U)⟩
  rw [x.1]
  refine wins_lift (live_cube _ _ _) ((Proto.complete_bind _ _).1 (k ⟨c, x.2⟩)) fun o k =>
    wins_lift (live_cube _ _ _) ((Proto.complete_bind _ _).1 k) fun o' k => k.imp fun p k => ⟨⟨z, le_top⟩, fun ζ => (k ζ).imp fun v' k =>
      ⟨⟨inferInstance, le_top⟩, fun γ => (k γ).imp fun g k => ⟨⟨inferInstance, le_top⟩, fun q => read_pts w.1 (U := U) (by simp) _ fun c y => ?_⟩⟩⟩
  refine ⟨rfl, (k q).imp_right (.imp_right (.imp_right fun a i => mem_filter.2 ⟨hp q i, ?_⟩)), List.forall_mem_singleton.2 fun q => (ne q).2, U, rfl, pin⟩
  simpa only [Last.Pass, y, e] using (mem_filter.1 (a i)).2
variable [Algebra F2 K]
/-- Verifiers built to all entries; those of one level name the prover's table. -/
theorem back_pins (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card K = 2 ^ 128) :
    ∃ (Y : {E // E ∈ ents} → Type) (_ : ∀ E, Fintype (Y E)) (Sg : ∀ E, (ℕ → ℝ≥0) → BlockRowFolds.Stage K (Y E) × IStage ℕ (List K) K (Y E))
      (κ : ∀ E, Fin E.1.lv0.w × Fin E.1.lv0.k ↪ Y E), (∀ E, Seal.Built B E.1.top E.1.ins (Y E) (Sg E)) ∧
      ∀ E, E.1.ins = [] → Pins 1024 (Sg E 0).2 fun φ => ∀ y ∉ Set.range (κ E), φ y = 0 := by
  have key : ∀ {top : Lv} {d} (_ : top.w < 1024) (H : (top.last d).Holds) (_ : top.w ≤ 2 ^ top.R ∧ 2 ≤ top.k ∧ top.k < top.n) (l), Seal.Chain top l →
      (∀ v ∈ l, (v.1.inner v.2).Holds) → ∃ (Y : Type) (_ : Fintype Y) (S : (ℕ → ℝ≥0) → BlockRowFolds.Stage K Y × IStage ℕ (List K) K Y)
        (ι : Fin (low l top).w × Fin (low l top).k ↪ Y), Seal.Built B top l Y S ∧ (l = [] → Pins 1024 (S 0).2 fun φ => ∀ y ∉ Set.range ι, φ y = 0) := by
    intro top d wn H h l ch hs
    rcases l with _ | ⟨v, l⟩
    swap
    · obtain ⟨Y, i, S, ι, b, -⟩ := built_shuts hB hF rfl H h _ ch hs
      exact ⟨Y, i, S, ι, b, nofun⟩
    have h4 := rank4 hB hF
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ 64 := ⟨_, rfl⟩
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have s11 : top.n ≤ 2 ^ 31 := H.shape.2.2.2.2.2.2.2.2.2.2
    obtain ⟨D, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := top.n) (by rw [card_univ, hB]; omega)
    obtain ⟨l, -, a2, a3, a4, -, -, -, a8⟩ := BlockRowFolds.level_exists (F := K) D (ν := top.lm) (H := top.H) (lc := top.k) 0 0 h.2.1
      (hn ▸ h.2.2) Nat.lt_two_pow_self.le h4
    rw [hB, hF, ← pow_mul] at a8
    obtain ⟨L, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := BlockRowFolds.last_exists l (card_pos.1 (by omega)) h.1 top.np
    have c : Fin top.k ≃ (Fin L.ν → Bool) × Fin L.H := Fintype.equivOfCardEq (by simp [b2, a2, b3, a4]; rfl)
    have dk : L.d + 1 = top.k := by rw [b4, l.hk, a3, a4]; rfl
    have zs : 2 ^ 128 - 2 ^ 64 ≤ #L.Z := b8 ▸ a8
    exact ⟨_, inferInstance, _, (((finCongr b5.symm).toEmbedding.trans L.idx).prodMap c.toEmbedding).trans
      (Equiv.prodAssoc _ _ _).symm.toEmbedding, .last L ⟨b7.trans h4, dk, b5, b6, b3.trans a4, b1,
        b2.trans a2, zs⟩ D hn _ (near64 hN D hn (by omega)) posB (rdK (.refl _)), fun _ => (pins_last L (by omega) b9 _ _ _ _ _ _ _
        (BlockRowFolds.last_row H hB L (b7.trans h4) (by show _ = top.k - 1; omega) b5 b6 (by omega) D hn.le 0).2.1 _
        (fun q i => (word _ _ _).2) ((writes' hB (b5 ▸ wn) (.refl _)).imp_right fun k U _ => k U fun _ b n => absurd ⟨b, rfl⟩ n)).mono
        fun φ z y n => z y fun ⟨a, e⟩ => n ⟨_, congrArg (·.1.1) e⟩⟩
  choose Y i Sg κ b c using fun E : {E // E ∈ Seal.ents} => have h := Seal.ents_hold _ E.2
    key (ents_small _ E.2).1 h.last h.shape.2.2.1.2.2 _ h.shape.2.2.2 h.inner
  exact ⟨Y, i, Sg, κ, b, c⟩
end LoggedLedger
#print axioms LoggedLedger.back_pins
