import Vrf.Ring.Witness.HonestToy
/-! # Witnesses, broken schemes and pins for the games beside honest members -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Scheme
open scoped ENNReal
section
variable {W : Ideal.World} {K X M V Y : Type} [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y]
  (S : Scheme W K X M V) {U : ℕ}
theorem crowd_all (all : ∀ s π, S.Γ.verify s π = pure true) (l : (Fin U → V) → List S.Sub) :
    S.real (S.crowded (Y := Y) fun pk => pure (l pk)) = (across fun ω k => ind (∃ x, ∃ l' : List S.Sub,
      (∀ u ∈ l', u ∈ l (S.keys ω k) ∧ u.x = x) ∧ ((l'.flatMap fun u => S.T.keys u.ring).toFinset.filter
        fun a => ∀ i, a ≠ S.keys ω k i).card < (l'.map (·.v)).toFinset.card)).toReal := by
  rw [Scheme.real_eq]; congr 2; funext ω k
  show mean (lawWith (S.members ω k) _ _) _ = _
  have e (H : X × V → Y) (T) := lawWith_forEach (h := beside (S.members ω k) H) (s := T) (v := fun u : S.Sub => (u, stm ω u))
    (f := fun u => (fun root => (u, ⟨root, u.x, u.m, u.v⟩)) <$> up (S.base (up (S.T.root u.ring).prog))) fun u => by
      simp only [lawWith_map, beside_up, members_base, both_calc, PMF.pure_map, stm]
  have e' (T) := lawWith_forEach (h := S.members ω k) (s := T) (v := fun u : S.Sub × S.St => (u.1, true))
    (f := fun u => (u.1, ·) <$> S.base (S.verify u.2 u.1.π)) fun u => by
      simp only [lawWith_map, members_base, both_verify, all, lawWith_pure, PMF.pure_map]
  simp [crowded, fresher, mean_lawWith_seq, aside_unif, mean_lawWith_map, e, e']
omit [Fintype X] [Fintype V] in
theorem ring_coll (g : (Fin U → V) → S.T.Ring) (x m v π) :
    coll S.F (S.forgeColl (Y := Y) fun pk => pure (.ring (g pk) x m v π)) = 0 := by
  refine ((by simp only [coll, forgeColl, LawfulMonad.bind_assoc, pure_bind]; rfl : _ = _).trans
    (S.closed_pr (S.opening (Y := Y) fun pk : Fin U → V => pure (.ring (g pk) x m v π)) fun ω k r =>
    ∃ a k₁ k₂, (match r.2.1, r.2.2.2.2 with | .frame s _ i _, some f => some (some s.x, f.1, k i) | _, _ => none) = some (a, k₁, k₂) ∧
      k₁ ≠ k₂ ∧ (S.F k₁ a).val ω = (S.F k₂ a).val ω)).trans ?_
  simp [run_opening, scene, claimBody, mean_lawWith_map, across, ind]
end
variable {names lax deaf : Prop} {σ : PairSt → Bool}

abbrev Asks := (pair names lax deaf σ).Ask 1
/-- Member 0 proves on the ring `g` with the message `false`. -/
abbrev ask (g : List Bool) : Asks (names := names) (lax := lax) (deaf := deaf) (σ := σ) := .prove 0 g () () false
/-- Accepts if the tag of a proof for the ring of both keys is the member's public key. -/
def reader : (pair names lax deaf σ).Attacker 1 Prop := fun pk =>
  (fun r : Option (Bool × Option (Bool × Bool)) => ∃ v m, r = some (v, some (pk 0, m))) <$> call (R := Ask.Reply _) (ask [false, true])
/-- Asks for a proof on the member's ring, and hands it in with the message `m`. -/
def replay (m : Bool) : (pair names lax deaf σ).Forger 1 Bool := fun pk =>
  (fun r : Option (Bool × Option (Bool × Bool)) => .ring [pk 0] () m (r.elim false (·.1)) ((r.bind (·.2)).getD (false, false))) <$>
    call (R := Two (Ask.Reply _) fun _ => Bool) (.inl (ask [pk 0]))
theorem mem_both (b : Bool) : b ∈ [false, true] := by cases b <;> simp


theorem reader_real : (pair True lax deaf σ).real reader = 1 := by
  rw [Scheme.real_eq]
  show (across fun ω k => mean (lawWith ((pair True lax deaf σ).members ω k) _ _) _).toReal = 1
  unfold reader; simp [across, Scheme.whole, verdict, passes, ind, lawWith_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, noting, beside, members_prove, members_value, members_base, both_verify, Calc.pure, PMF.pure_map, mean_map, mem_both, keys, vals]
theorem half_at {ι : Type} [Finite ι] [Fintype (ι → Bool)] (z : ι) (c : (ι → Bool) → Bool)
    (hc : ∀ g v, c (update g z v) = c g) : mean (unif (ι → Bool)) (fun g => ind (c g = g z)) = 2⁻¹ := by
  rw [mean_update z, mean_comm]; simp [hc, half]
theorem reader_ideal : (pair names lax deaf σ).ideal reader = 1 / 2 := by
  rw [Scheme.ideal_eq _ _ false, Scheme.blind]
  simp only [reader, mean_lawWith_map, lawWith_call, shade_prove, host, sim_simulate, record, Calc.pure, mem_both, or_true, if_true,
    serve_pure, lawWith_pure, PMF.pure_map, mean_pure, mean_const]
  simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq', and_true, exists_eq_left']
  exact (congrArg ENNReal.toReal (@half_at _ _ (_) ((0 : Fin 1), (none : Option Unit))
    (fun f => σ (⟨[false, true], (), false, f (0, some ())⟩, ())) fun g v => by simp)).trans (by simp)
/-- **Proofs that name the member** lose part 3 against every simulator, while the function is perfect. -/
theorem naming_loses : (pair True lax deaf σ).real reader - (pair True lax deaf σ).ideal reader = 1 / 2 ∧
    ∀ D : PrfAdv .none 1 _ _, prf (pair True lax deaf σ).F D = 0 :=
  ⟨by rw [reader_real, reader_ideal]; norm_num, pair_prf 1⟩
theorem replay_wins (m : Bool) : (pair names lax deaf σ).real (judged _ (replay m)) = if m = true ∧ (lax ∨ deaf) then 1 else 0 := by
  rw [judged_eq]; unfold replay
  simp only [serve_map, serve_call]
  cases m <;> simp [across, Scheme.whole, verdict, passes, ind, lawWith_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, noting, beside, members_prove, members_value, members_base, both_verify, Calc.pure, PMF.pure_map, mean_map, mem_both, keys, vals]
  split <;> simp
/-- Hands in a proof for the ring `g` with no request. -/
def bare (Y : Type) (g : (Fin 1 → Bool) → List Bool) : (pair names lax deaf σ).Forger 1 Y :=
  fun pk => pure (.ring (g pk) () false true (false, false))
theorem bare_wins (Y : Type) [Fintype Y] [Nonempty Y] : (pair names lax deaf σ).real (judged _ (bare Y fun pk => [pk 0])) = 1 ∧
    (pair names lax deaf σ).real (judged _ (bare Y fun pk => [pk 0, !pk 0])) = 0 := by
  constructor <;> rw [judged_eq] <;> unfold bare <;> simp [across, Scheme.whole, verdict, passes, ind, lawWith_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, noting, beside, members_prove, members_value, members_base, both_verify, Calc.pure, PMF.pure_map, mean_map, mem_both, keys, vals]
/-- Claims the member's output for the member's value, or for the other one. -/
def blame (b : Bool) : (pair names lax deaf σ).Forger 1 Bool := fun _ =>
  (fun v : Bool => .frame ⟨[], (), false, b ^^ v⟩ (false, false) 0 ()) <$> call (R := Two (Ask.Reply _) fun _ => Bool) (.inl (.value 0 ()))
theorem blame_wins : (pair names True deaf σ).real (judged _ (blame false)) = 1 ∧
    (pair names True deaf σ).real (judged _ (blame true)) = 1 / 2 ∧ ∀ b, (pair names False deaf σ).real (judged _ (blame b)) = 0 := by
  refine ⟨?_, ?_, fun b => ?_⟩ <;> rw [judged_eq] <;> unfold blame <;> simp only [serve_map, serve_call] <;> simp [across, Scheme.whole, verdict, passes, ind, lawWith_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, noting, beside, members_prove, members_value, members_base, both_verify, Calc.pure, PMF.pure_map, mean_map, mem_both, keys, vals]
  have (k : Fin 1 → Bool × Bool) : mean (unif (Unit × Bool → Bool)) (fun H => if H ((), !(k 0).2) = H ((), (k 0).2) then 1 else 0) = 2⁻¹ := by
    convert half_at ((), (k 0).2) (fun H => H ((), !(k 0).2)) fun g v => by simp
    unfold ind; congr
  rw [mean_comm, mean_congr _ fun k _ => by convert this k]; simp
/-- Hands in the listed values for the ring `g`. -/
def crowd (g : (Fin 1 → Bool) → List Bool) (l : List Bool) : (pair names lax deaf σ).Crowd 1 Bool :=
  fun pk => pure (l.map fun v => ⟨g pk, (), false, v, (false, false)⟩)
theorem crowd_wins : (pair names True deaf σ).real (crowded _ (crowd (fun pk => [pk 0]) [true])) = 1 ∧
    (pair names True deaf σ).real (crowded _ (crowd (fun pk => [!pk 0]) [true, false])) = 1 ∧
    (pair names True deaf σ).real (crowded _ (crowd (fun pk => [!pk 0]) [true])) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> refine (crowd_all (pair names True deaf σ) (fun _ _ => congrArg pure (by simp)) _).trans ?_ <;>
    rw [across, mean_pure]
  · rw [mean_congr _ (g' := fun _ => 1) fun k _ => ind_pos ⟨(), _, fun u h => ⟨h, rfl⟩, by simp [Finset.filter_singleton]⟩]; simp
  · rw [mean_congr _ (g' := fun _ => 1) fun k _ => ind_pos ⟨(), _, fun u h => ⟨h, rfl⟩, by simp [Finset.filter_singleton]⟩]; simp
  · refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun k _ => (ind_neg ?_).le)))
    rintro ⟨_, l, h, lt⟩
    rcases l with _ | ⟨u, l⟩
    · simp at lt
    refine lt.not_ge ((Finset.card_le_one.2 fun a ha b hb => ?_).trans
      (Finset.one_le_card.2 ⟨!(pair names True deaf σ).keys () k 0, ?_⟩))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((@List.mem_toFinset _ (_) ..).1 ha)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((@List.mem_toFinset _ (_) ..).1 hb)
      rw [List.mem_singleton.1 (h x hx).1, List.mem_singleton.1 (h y hy).1]
    · rw [List.mem_singleton.1 (h u List.mem_cons_self).1]; simp [Fin.forall_fin_one]
theorem gap_eq (m : Bool) : (pair names False False σ).real (gapped _ fun pk : Fin 1 → Bool => pure (0, [pk 0], (), (), m)) = 0 := by
  rw [Scheme.real_eq]
  show (across fun ω k => mean (lawWith ((pair names False False σ).members ω k) _ _) _).toReal = 0
  unfold gapped; simp [across, Scheme.whole, verdict, passes, ind, lawWith_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, noting, beside, members_prove, members_value, members_base, both_verify, Calc.pure, PMF.pure_map, mean_map, mem_both, keys, vals]
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun k _ => ?_)))
  erw [members_base, both_verify]; simp

/-- **The premises hold together,** honest requests are served with proofs that verify, and neither a replayed statement nor a
replayed proof under another message wins. -/
theorem sound_pair : let S := pair False False False fun _ => false
    S.Costs (fun _ => true) 0 0 0 0 ∧ S.PathCost (fun _ => true) 0 ∧ S.Γ.Lawful 0 0 0 0 ∧ S.Γ.Hides S.ν (fun _ _ => 0) ∧
    S.Γ.Extracts S.ν (fun _ _ _ => 0) ∧ (∀ U (D : PrfAdv .none U _ _), prf S.F D = 0) ∧ (∀ k a, NoDraw (S.F k a).prog) ∧
    Nonempty S.Listed ∧ Nonempty (S.Forgery 1) ∧ Nonempty (S.Request 1) ∧
    (∀ m, S.real (S.gapped fun pk : Fin 1 → Bool => pure (0, [pk 0], (), (), m)) = 0) ∧
    S.real (fun pk : Fin 1 → Bool => (fun r : Option (Bool × Option (Bool × Bool)) => ∃ v π, r = some (v, some π)) <$>
      call (R := Ask.Reply S) (ask [pk 0])) = 1 ∧ (∀ m, S.real (S.judged (replay m)) = 0) ∧
    (reader : S.Attacker 1 Prop).Fits (fun _ => true) 0 0 0 1 ∧ (replay true : S.Forger 1 Bool).Fits (fun _ => true) 0 0 0 1 0 := by
  refine ⟨⟨fun _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ => trivial⟩, fun _ _ _ => trivial, pair_lawful,
    pair_hides, pair_extracts, pair_prf, fun _ _ => trivial, ⟨every⟩, ⟨.ring [] () false false (false, false)⟩,
    ⟨(0, [], (), (), false)⟩, gap_eq, ?_, fun m => by simp [replay_wins],
    ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
      fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  rw [Scheme.real_eq]
  show (across fun ω k => mean (lawWith ((pair False False False fun _ => false).members ω k) _ _) _).toReal = 1
  simp [across, Scheme.whole, verdict, passes, ind, lawWith_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, noting, beside, members_prove, members_value, members_base, both_verify, Calc.pure, PMF.pure_map, mean_map, mem_both, keys, vals]
/-- **A verifier that ignores the message, or accepts all,** loses part 4 to a replay under another message. A replay of the
same statement does not count, nor does a ring with a dishonest key. -/
theorem replay_loses : (pair names False True σ).real (judged _ (replay true)) = 1 ∧ (pair names True deaf σ).real (judged _ (replay true)) = 1 ∧
    (pair names True deaf σ).real (judged _ (replay false)) = 0 ∧
    (pair names True deaf σ).real (judged _ (bare Bool fun pk => [pk 0, !pk 0])) = 0 := by
  simp [replay_wins, (bare_wins Bool).2]
/-- **The term U·|K|/|V| is needed:** where public keys have openings a forger wins, and the other terms add up to 1/4. -/
theorem opening_needed : let S := pair False False False fun _ => false; let A : S.Forger 1 (Fin 8) := bare _ fun pk => [pk 0]
    S.real (S.judged A) = 1 ∧ S.Γ.slack S.env (S.zkR (S.judged A)) + S.Γ.simExt S.env (S.forgeExt A) + stray S.T (S.forgeStray A)
      + coll S.F (S.forgeColl A) + prf S.F (S.forgePrf A) + ((0 : ℕ) + 2) ^ 2 / (2 * Fintype.card (Fin 8)) ≤ 1 / 4 := by
  intro S A
  have fit : A.Fits (fun _ => true) 0 0 0 0 0 := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  have h1 := pair_hides _ _ Ideal.World.none.env _ _ _
    (zkR_fits (judged_fits (i := 0) (r := 0) (fun _ => trivial) (fun _ => trivial) pair_lawful fit))
  have h2 := pair_extracts _ _ _ Ideal.World.none.env _ _ _ _ (forgeExt_fits fit)
  have h3 : coll S.F (S.forgeColl A) = 0 := ring_coll S _ _ _ _ _
  refine ⟨(bare_wins _).1, ?_⟩
  rw [h3, pair_prf, toy_stray]; unfold Scheme.env; norm_num; linarith
end Vrf.Ring.Witness
