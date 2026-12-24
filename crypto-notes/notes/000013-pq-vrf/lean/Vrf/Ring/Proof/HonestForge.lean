import Vrf.Ring.Proof.HonestClaim
import Vrf.Ring.Proof.HonestSecret
/-! # Theorem 1, part 4 -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
theorem query_sim {S W Z P K α : Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (ν) (b : Bool) (p : Prog Z V α)
    (u : At Γ) : ∀ r ∈ (lawWith (under (ro ν) (Γ.query b)) p u).support, r.2.1.simulated = u.1.simulated :=
  fun r hr => lawWith_inv (Inv := fun t : At Γ => t.1.simulated = u.1.simulated)
    (fun z t i r hr => (query_simulated Γ ν b z t r hr).trans i) p rfl r hr
namespace Scheme
variable {W : Ideal.World} {K X M V Y E α : Type} {RE : E → Type} (S : Scheme W K X M V) {U : ℕ} (ω : W.Ω)
/-- What a check finds, from the verdict and the extractor's output. -/
def found (s : S.St) (r : Bool × Option S.Wit) : S.Found :=
  (r.1, r.2.bind fun w => if S.rel (s, (S.inst s).val ω) w then some (S.key w, S.path w, (S.F (S.key w) none).val ω) else none)
theorem host_check (f : (e : E) → RE e) (b : Bool) (s : S.St) (π : S.Pf) (u : S.At) :
    lawWith (S.host ω f b) (S.check s π) u =
      (lawWith (under (ro S.ν) (S.Γ.query b)) (S.Γ.verify (s, (S.inst s).val ω) π) u).map fun r =>
        (S.found ω s (checked S.Γ b (s, (S.inst s).val ω) π u.1 r.1 r.2.1).1,
          (checked S.Γ b (s, (S.inst s).val ω) π u.1 r.1 r.2.1).2, r.2.2) := by
  rw [check, lawWith_seq, host_pub, PMF.pure_bind, lawWith_seq, lawWith_call, host, sim_check, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  simp only [Function.comp, found]
  split
  · rename_i e; rw [e]; rfl
  · rename_i w e; rw [e, Option.bind_some]
    split
    · rw [lawWith_map]; exact (congrArg _ (S.host_pub ω f b ..)).trans (PMF.pure_map ..)
    · rfl
/-- An accepted proof of a statement that was not simulated gives a key and a path, or the extractor has failed. -/
theorem found_or (s : S.St) (π : S.Pf) (t t' : S.Γ.State) (n : ∀ c, (s, c) ∉ t.simulated) :
    (checked S.Γ true (s, (S.inst s).val ω) π t true t').2.failed ∨
    ∃ k p, (S.found ω s (checked S.Γ true (s, (S.inst s).val ω) π t true t').1).2 = some (k, p, (S.F k none).val ω) ∧
      (S.T.opens s.root p ((S.F k none).val ω)).val ω ∧ (S.F k (some s.x)).val ω = s.v := by
  by_cases h : ∃ w ∈ S.Γ.extract t'.log (s, (S.inst s).val ω) π, S.rel (s, (S.inst s).val ω) w
  · obtain ⟨w, e, r⟩ := h
    exact .inr ⟨S.key w, S.path w, by simp [found, checked, Option.mem_def.1 e, r], S.sound ω s w r⟩
  · exact .inl (.inr ⟨⟨rfl, fun s' hs e => n s'.2 (by have : s'.1 = s := S.apart _ _ e; rw [← this]; exact hs)⟩, h⟩)
variable [Fintype Y] [Nonempty Y] (A : S.Forger U Y)
/-- The run of the forger and of the verifier's queries, in which all events are read. -/
def scene (f : Fin U × Option X → V) (φ : (S.Forgery U × S.St × S.Pf × Prop) × (X × V → Option Y) × S.At → Bool × S.At → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (S.outer ω true f fun i => f (i, none)) (S.claimBody A fun i => f (i, none)) (fun _ => none, first₀ S.Γ)) fun r =>
    mean (lawWith (under (ro S.ν) (S.Γ.query true)) (S.Γ.verify (r.1.2.1, (S.inst r.1.2.1).val ω) r.1.2.2.1) r.2.2) (φ r)
/-- The state and the finding after the check. -/
abbrev after (r : (S.Forgery U × S.St × S.Pf × Prop) × (X × V → Option Y) × S.At) (y : Bool × S.At) :=
  checked S.Γ true (r.1.2.1, (S.inst r.1.2.1).val ω) r.1.2.2.1 r.2.2.1 y.1 y.2.1
theorem run_opening (f : Fin U × Option X → V) (φ) : mean (S.run (RE := Vals U X V) ω f true (S.opening A)) φ =
    S.scene ω A f fun r y => φ ((fun i => f (i, none), r.1.1, r.1.2.1, S.found ω r.1.2.1 (S.after ω r y).1), (S.after ω r y).2, y.2.2) := by
  simp only [run, opening, mean_lawWith_seq, run_simulated, mean_map, shade_claimed, mean_lawWith_map, host_check, scene]
theorem run_judged (f : Fin U × Option X → V) (φ) :
    mean (lawWith (S.shade ω true f fun i => f (i, none)) (S.judged A fun i => f (i, none)) (first₀ S.Γ)) φ =
    S.scene ω A f fun r y => φ (y.1 = true ∧ r.1.2.2.2, y.2) := by
  simp only [judged, mean_lawWith_seq, shade_claimed, shade_verify, mean_lawWith_pure, scene]
theorem run_forgePrf (f : Fin U × Option X → V) :
    mean (S.run (RE := Vals U X V) ω f true (S.opening A >>= fun r =>
      ((∃ f ∈ r.2.2.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·) <$> S.opened r.1)) (fun r => ind r.1) =
    S.scene ω A f fun r y => ind ((∃ g ∈ (S.found ω r.1.2.1 (S.after ω r y).1).2, ∃ i, g.2.2 = f (i, none)) ∨
      S.Opened ω (fun i => f (i, none)) y.2) := by
  rw [run, mean_lawWith_seq]; simp only [mean_lawWith_map, run_opened, mean_pure]
  exact S.run_opening ..
variable [Fintype K] [Nonempty K]
theorem closed_pr {β : Type} (p : S.Sim _ (Vals U X V) β) (P : W.Ω → (Fin U → K) → β → Prop) :
    W.Pr (fun ω => sample (unif (Fin U → K)) >>= fun k => closeWorld (S.values k) (S.inside true p) >>= fun r => pure (P ω k r)) =
    (across fun ω k => mean (S.run (RE := Vals U X V) ω (S.vals ω k) true p) fun r => ind (P ω k r.1)).toReal := by
  rw [world_pr, across]; congr 2; funext ω
  rw [fixed_seq]; show mean (PMF.bind (PMF.bind _ _) _) _ = _
  simp only [mean_bind, fixed, mean_pure]; congr 1; funext k
  rw [fixed_seq, fixed_close ω (h := S.values k) (f := S.vals ω k) fun e => Calc.runs .., fixed_inside, mean_bind, mean_map]
  exact congrArg _ (funext fun r => mean_pure ..)
theorem ext_eq {β : Type} (p : S.Sim _ (Vals U X V) β) :
    S.Γ.simExt S.env (sample (unif (Fin U → K)) >>= fun k => (fun _ => ()) <$> S.close (S.values k) p) =
    (across fun ω k => mean (S.run (RE := Vals U X V) ω (S.vals ω k) true p) fun r => ind r.2.1.failed).toReal := by
  rw [System.simExt, env, rom_pr, across]; congr 2; funext ω
  rw [mean_lawWith_map, both_ideal, mean_map, mean_lawWith_sample_seq]; congr 1; funext k
  rw [mean_lawWith_map, S.sim_close ω (RE := Vals U X V) (S.vals ω k) true (h := S.values k) fun e => Calc.runs ..]; rfl
theorem across_ne {φ : W.Ω → (Fin U → K) → ℝ≥0∞} (h : ∀ ω k, φ ω k ≤ 1) : across φ ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ (h _)
variable [Fintype X] [Fintype V] [Nonempty V]
/-- The extracted key or a guess opens a uniform public key. -/
theorem forgePrf_ideal : prfIdeal (S.forgePrf A) ≤ U * Fintype.card K / Fintype.card V := by
  rw [forgePrf, prfIdeal_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ S.blind_open)
  refine mean_mono _ fun ω _ => mean_mono _ fun f _ => (S.run_forgePrf ..).le.trans
    (mean_le _ fun r _ => mean_le _ fun y _ => ind_mono ?_)
  rintro (⟨g, hg, i, e⟩ | ⟨i, h⟩)
  · obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hg)
    split at hw <;> cases hw
    exact ⟨i, _, e⟩
  · obtain ⟨g, -, e⟩ := List.mem_map.1 h; exact ⟨i, _, e⟩
theorem unforgeable_at (q : ℕ) (c : ∀ pk, (A pk).Calls second q) :
    S.real (S.judged A) ≤ S.Γ.slack S.env (S.zkR (S.judged A)) + S.Γ.simExt S.env (S.forgeExt A) + stray S.T (S.forgeStray A)
    + coll S.F (S.forgeColl A) + prf S.F (S.forgePrf A) + (q + 2) ^ 2 / (2 * Fintype.card Y) + U * Fintype.card K / Fintype.card V := by
  have h1 := S.zk_guessed (S.judged A)
  have h2 := S.forgePrf_ideal A
  have h4 := le_abs_self (prfReal S.F (S.forgePrf A) - prfIdeal (S.forgePrf A))
  have e1 : S.Γ.simExt S.env (S.forgeExt A) = _ := S.ext_eq _
  have e2 : stray S.T (S.forgeStray A) = _ :=
    (by simp only [stray, forgeStray, bind_assoc, pure_bind]; rfl : _ = _).trans (S.closed_pr (S.opening A) fun ω _ r => ∃ g p v,
      (match r.2.1, r.2.2.2.2 with | .ring g .., some f => some (g, f.2) | _, _ => none) = some (g, p, v) ∧ v ∉ S.T.keys g ∧
        (S.T.opens ((S.T.root g).val ω) p v).val ω)
  have e3 : coll S.F (S.forgeColl A) = _ :=
    (by simp only [coll, forgeColl, bind_assoc, pure_bind]; rfl : _ = _).trans (S.closed_pr (S.opening A) fun ω k r => ∃ a k₁ k₂,
      (match r.2.1, r.2.2.2.2 with | .frame s _ i _, some f => some (some s.x, f.1, k i) | _, _ => none) = some (a, k₁, k₂) ∧
        k₁ ≠ k₂ ∧ (S.F k₁ a).val ω = (S.F k₂ a).val ω)
  have e4 : prfReal S.F (S.forgePrf A) = _ := S.prfReal_eq ..
  suffices (across fun ω k => mean (lawWith (S.shade ω true (S.vals ω k) (S.keys ω k)) (S.judged A (S.keys ω k)) (first₀ S.Γ))
      fun r => ind (r.1 ∨ S.Opened ω (S.keys ω k) r.2)).toReal ≤ S.Γ.simExt S.env (S.forgeExt A) + stray S.T (S.forgeStray A)
      + coll S.F (S.forgeColl A) + prfReal S.F (S.forgePrf A) + (q + 2) ^ 2 / (2 * Fintype.card Y) by
    rw [System.slack, zk_real, prf]; linarith
  have n {β : W.Ω → (Fin U → K) → Type} (l : ∀ ω k, PMF (β ω k)) (P : ∀ ω k, β ω k → Prop) :
      (across fun ω k => mean (l ω k) fun r => ind (P ω k r)) ≠ ⊤ := across_ne fun _ _ => mean_ind_le_one ..
  rw [e1, e2, e3, e4, ← ENNReal.toReal_add (n _ _) (n _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨n _ _, n _ _⟩) (n _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n _ _, n _ _⟩, n _ _⟩) (n _ _)]
  refine toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n _ _, n _ _⟩, n _ _⟩, n _ _⟩)
    (by positivity) ?_
  simp only [across, ← mean_add]
  rw [← mean_add_const]; refine mean_mono _ fun ω _ => ?_
  rw [← mean_add_const]; refine mean_mono _ fun k _ => ?_
  have bd := keeps_birthday (S.shade ω true (S.vals ω k) (S.keys ω k)) _ (S.calls_claimBody _ (c (S.keys ω k))) (first₀ S.Γ)
  rw [run_judged, run_forgePrf]; simp only [run_opening]
  push_cast at bd
  refine le_trans ?_ (add_le_add le_rfl bd)
  simp only [scene, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun y _ => le_trans (ind_mono ?_) ((ind_or_le ..).trans (add_le_add ((ind_or_le ..).trans (add_le_add
    ((ind_or_le ..).trans (add_le_add (ind_or_le ..) le_rfl)) le_rfl)) le_rfl))
  rintro (⟨ok, w⟩ | o)
  swap; · exact .inl (.inr (.inr o))
  obtain ⟨new, mean | cl⟩ := S.claim_means ω true _ _ A r hr w
  swap; · exact .inr cl
  simp only [after, ok]
  obtain fail | ⟨k', p, e, o, v⟩ := S.found_or ω r.1.2.1 r.1.2.2.1 r.2.2.1 y.2.1 new
  · exact .inl (.inl (.inl (.inl fail)))
  rw [e]
  rcases r with ⟨⟨⟨g, x, m, v', π⟩ | ⟨s', π, i, x'⟩, s, π', P⟩, T⟩
  · by_cases l : (S.F k' none).val ω ∈ S.T.keys g
    · exact .inl (.inr (.inl ⟨_, rfl, mean.2 _ l⟩))
    · exact .inl (.inl (.inl (.inr ⟨g, p, _, rfl, l, mean.1 ▸ o⟩)))
  · obtain ⟨e₁, e₂, m⟩ := mean
    dsimp only at e₁ e₂; subst e₁ e₂
    by_cases l : k' = k i
    · exact .inl (.inr (.inl ⟨_, rfl, i, by rw [l]; rfl⟩))
    · exact .inl (.inl (.inr ⟨_, _, _, rfl, l, v.trans m⟩))
end Scheme
theorem unforgeable : Unforgeable := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ A q c => S.unforgeable_at A q c
end Vrf.Ring
