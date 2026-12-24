import Vrf.Ring.Proof.HonestRuns
/-! # The reduction to hiding: its real game is the real world, and its simulated game the shadows' -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
namespace Scheme
variable {W : Ideal.World} {K X M V α σ : Type} (S : Scheme W K X M V) {U : ℕ} (ω : W.Ω)

def asks (p : Prog W.Z W.R α) : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf α :=
  p.via fun z => call (R := Nizk.Ask.Reply W.R S.RZ S.Pf) (.other z)
/-- The host inside `zkR`. -/
def zkHost (k : Fin U → K) (pk : Fin U → V) : (c : S.Ask U) → Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf (c.Reply S)
  | .world z => S.asks (call z)
  | .hash z => call (R := Nizk.Ask.Reply W.R S.RZ S.Pf) (.hash z)
  | .value i x => S.asks (S.F (k i) (some x)).prog
  | .prove i root p x m => do
    if ← S.asks (S.T.opens root p (pk i)).prog then
      let v ← S.asks (S.F (k i) (some x)).prog
      let c ← S.asks (S.inst ⟨root, x, m, v⟩).prog
      let w ← S.asks (S.wit ⟨root, x, m, v⟩ (k i) p).prog
      (fun π => some (v, π)) <$> call (R := Nizk.Ask.Reply W.R S.RZ S.Pf) (.prove (⟨root, x, m, v⟩, c) w)
    else pure none
/-- The members' true values. -/
def vals (k : Fin U → K) : Fin U × Option X → V := fun p => (S.F (k p.1) p.2).val ω
abbrev keys (k : Fin U → K) : Fin U → V := fun i => S.vals ω k (i, none)
variable [Fintype K] [Nonempty K]
theorem zkR_eq (A : S.Attacker U Prop) : S.zkR A = sample (unif (Fin U → K)) >>= fun k =>
    each U (fun i => S.asks (S.F (k i) none).prog) >>= fun pk => (A pk).via (S.zkHost k pk) := rfl

section
variable {h : (c : Nizk.Ask W.Z S.Z (S.St × S.C) S.Wit) → σ → PMF (c.Reply W.R S.RZ S.Pf × σ)}
  (e : ∀ z s, h (.other z) s = .pure (W.g ω z, s))
include e
omit [Fintype K] [Nonempty K] in
theorem asks_calc (c : Calc W α) (s : σ) : lawWith h (S.asks c.prog) s = .pure (c.val ω, s) :=
  lawWith_calc (h := h) (fun z s => (lawWith_call _ _ s).trans (e z s)) c s
theorem zkR_law (A : S.Attacker U Prop) (s : σ) : lawWith h (S.zkR A) s = (unif (Fin U → K)).bind fun k =>
    lawWith (fun c s => lawWith h (S.zkHost k (S.keys ω k) c) s) (A (S.keys ω k)) s := by
  rw [zkR_eq, lawWith_sample_seq]; congr 1; funext k
  rw [lawWith_seq, lawWith_each (v := S.keys ω k) fun i => S.asks_calc ω e .., PMF.pure_bind, lawWith_via]
omit [Fintype K] [Nonempty K] in
theorem zk_prove (k : Fin U → K) (pk : Fin U → V) (i : Fin U) (root p x m) (s : σ) :
    lawWith h (S.zkHost k pk (.prove i root p x m)) s =
    if (S.T.opens root p (pk i)).val ω then
      (h (.prove (⟨root, x, m, S.vals ω k (i, some x)⟩, (S.inst ⟨root, x, m, S.vals ω k (i, some x)⟩).val ω)
        ((S.wit ⟨root, x, m, S.vals ω k (i, some x)⟩ (k i) p).val ω)) s).map fun r => (some (S.vals ω k (i, some x), r.1), r.2)
    else .pure (none, s) := by
  simp only [zkHost, lawWith_seq, S.asks_calc ω e, PMF.pure_bind]
  split
  · simp only [lawWith_seq, S.asks_calc ω e, PMF.pure_bind, lawWith_map, lawWith_call]; rfl
  · rfl
end

omit [Fintype K] [Nonempty K] in
theorem admits {k : Fin U → K} {i : Fin U} {root p x m} (o : (S.T.opens root p (S.keys ω k i)).val ω) (L) :
    S.Γ.Admits L (⟨root, x, m, S.vals ω k (i, some x)⟩, (S.inst ⟨root, x, m, S.vals ω k (i, some x)⟩).val ω)
      ((S.wit ⟨root, x, m, S.vals ω k (i, some x)⟩ (k i) p).val ω) :=
  ⟨(S.complete ω ⟨root, x, m, _⟩ (k i) p o rfl).1, fun o => absurd o S.fresh⟩

/-- The mean over the tables and the members' keys. -/
def across (φ : W.Ω → (Fin U → K) → ℝ≥0∞) : ℝ≥0∞ := mean W.μ fun ω => mean (unif (Fin U → K)) (φ ω)
theorem real_eq (A : S.Attacker U Prop) : S.real A = (across fun ω k => mean (lawWith (fun c T =>
    lawWith (both (W.g ω) S.ν) (S.member k (S.keys ω k) c) T) (A (S.keys ω k)) fun _ => none) fun r => ind r.1).toReal := by
  rw [real, Pr, world_pr, across]; congr 2; funext ω
  rw [fixed_aside, mean_map, lawWith_sample_seq, mean_bind]; congr 1; funext k
  rw [lawWith_seq, lawWith_each (v := S.keys ω k) fun i => (both_up ..).trans (by rw [Calc.runs, PMF.pure_map]; rfl),
    PMF.pure_bind, lawWith_via]
theorem zk_real (A : S.Attacker U Prop) : S.env.Pr (S.Γ.real (S.zkR A)) = S.real A := by
  rw [real_eq, env, rom_pr, across]; congr 2; funext ω
  have e (z : W.Z) (s) : under (both (W.g ω) S.ν) S.Γ.realHost (.other z) s = .pure (W.g ω z, s) := by
    simp only [under, System.realHost, lawWith_map, lawWith_call, both, PMF.pure_map]
  rw [System.real, mean_lawWith_map, mean_lawWith_serve, S.zkR_law ω e, mean_bind]; congr 1; funext k
  have up' {β : Type} (c : Calc W β) (T) : lawWith (both (W.g ω) S.ν) (up c.prog) T = .pure (c.val ω, T) :=
    (both_up ..).trans (by rw [Calc.runs, PMF.pure_map])
  rw [← lawWith_abs (h := fun c s => lawWith (under (both (W.g ω) S.ν) S.Γ.realHost) (S.zkHost k (S.keys ω k) c) s)
    Prod.snd ?_ _ ([], fun _ => none), mean_map]
  intro c s
  rcases c with z | z | ⟨i, x⟩ | ⟨i, root, p, x, m⟩
  · simp only [zkHost, asks, via_call, lawWith_call, e, PMF.pure_map, member, both]
  · simp only [zkHost, lawWith_call, under, System.realHost, lawWith_map, PMF.map_comp, member]; exact PMF.map_id _
  · simp only [zkHost, S.asks_calc ω e, PMF.pure_map, member, up']
  · simp only [S.zk_prove ω e, member, lawWith_seq, up', PMF.pure_bind]
    split
    · rename_i o
      simp only [under, System.realHost, if_pos (S.admits ω o _), lawWith_map, PMF.map_comp, lawWith_seq, up', PMF.pure_bind,
        prove]
      rfl
    · exact PMF.pure_map ..
/-- A right guess at the secret of a served request opens an honest public key. -/
theorem zk_guessed (A : S.Attacker U Prop) : S.env.Pr (Prod.fst <$> S.Γ.ideal true (S.Γ.orGuessed (S.zkR A))) ≤
    (across fun ω k => mean (lawWith (S.shade ω true (S.vals ω k) (S.keys ω k)) (A (S.keys ω k)) (first₀ S.Γ))
      fun r => ind (r.1 ∨ S.Opened ω (S.keys ω k) r.2)).toReal := by
  rw [env, rom_pr, across]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) (mean_mono _ fun ω _ => ?_)
  set h := under (sim S.Γ S.ν (W.g ω) true) S.Γ.forgetHost with hh
  have e (z : W.Z) (s) : h (.other z) s = .pure (W.g ω z, s) := by
    simp only [hh, under, System.forgetHost, lawWith_map, lawWith_call, sim_other, PMF.pure_map]
  rw [mean_lawWith_map, both_ideal, mean_map, System.orGuessed, mean_lawWith_seq, System.forget, mean_lawWith_serve, ← hh,
    S.zkR_law ω e, mean_bind]
  refine mean_mono _ fun k _ => ?_
  have prove (i root p x m s) (o : (S.T.opens root p (S.keys ω k i)).val ω) :
      lawWith h (S.zkHost k (S.keys ω k) (.prove i root p x m)) s =
      (S.shade ω true (S.vals ω k) (S.keys ω k) (.prove i root p x m) s.2).map fun r => (r.1,
        ((⟨root, x, m, S.vals ω k (i, some x)⟩, (S.inst ⟨root, x, m, S.vals ω k (i, some x)⟩).val ω),
          (S.wit ⟨root, x, m, S.vals ω k (i, some x)⟩ (k i) p).val ω) :: s.1, r.2) := by
    rw [S.zk_prove ω e]
    simp only [shade_prove, if_pos o, hh, under, System.forgetHost, if_pos (S.admits ω o _), lawWith_map,
      lawWith_call, PMF.map_comp, host, sim_simulate]
    rfl
  have other (c s) (n : ∀ i root p x m, c = .prove i root p x m → ¬ (S.T.opens root p (S.keys ω k i)).val ω) :
      lawWith h (S.zkHost k (S.keys ω k) c) s =
      (S.shade ω true (S.vals ω k) (S.keys ω k) c s.2).map fun r => (r.1, s.1, r.2) := by
    rcases c with z | z | ⟨i, x⟩ | ⟨i, root, p, x, m⟩
    · simp only [zkHost, asks, via_call, lawWith_call, e, PMF.pure_map, shade_world]
    · simp only [zkHost, lawWith_call, hh, under, System.forgetHost, lawWith_map, PMF.map_comp, shade_hash, sim_hash]; rfl
    · simp only [zkHost, S.asks_calc ω e, PMF.pure_map, shade_value]; rfl
    · rw [S.zk_prove ω e]; simp only [shade_prove, if_neg (n _ _ _ _ _ rfl), PMF.pure_map]
  rw [← lawWith_abs (h := fun c s => lawWith h (S.zkHost k (S.keys ω k) c) s) Prod.snd ?_ _ ([], first₀ S.Γ), mean_map]
  · refine mean_mono _ fun r hr => ?_
    have inv := lawWith_inv (h := fun c s => lawWith h (S.zkHost k (S.keys ω k) c) s)
      (Inv := fun s => ∀ x ∈ s.1, ∃ i, S.key x.2 = k i) (fun c s i r hr => ?_) _ (by simp) r hr
    · rw [mean_lawWith_call_seq, sim_guesses, mean_pure, mean_lawWith_pure]
      refine ind_mono (Or.imp_right fun ⟨x, hx, hg⟩ => ?_)
      obtain ⟨i, hi⟩ := inv x hx
      exact ⟨i, List.mem_map.2 ⟨_, hg, by simp only [S.guessed, hi]; rfl⟩⟩
    · by_cases n : ∀ i root p x m, c = .prove i root p x m → ¬ (S.T.opens root p (S.keys ω k i)).val ω
      · rw [other c s n] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact i
      · push Not at n; obtain ⟨j, root, p, x, m, rfl, o⟩ := n
        rw [prove _ _ _ _ _ _ o] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact List.forall_mem_cons.2 ⟨⟨j, (S.complete ω ⟨root, x, m, _⟩ (k j) p o rfl).2⟩, i⟩
  · intro c s
    by_cases n : ∀ i root p x m, c = .prove i root p x m → ¬ (S.T.opens root p (S.keys ω k i)).val ω
    · rw [other c s n, PMF.map_comp]; exact PMF.map_id _
    · push Not at n; obtain ⟨j, root, p, x, m, rfl, o⟩ := n
      rw [prove _ _ _ _ _ _ o, PMF.map_comp]; exact PMF.map_id _
end Scheme
end Vrf.Ring
