import Vrf.Nizk.Witness.Spec
import Vrf.Nizk.Proof.Rom
/-! # The proof for a linear map meets the bounds -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common Function Vrf.Nizk.System
open scoped ENNReal
attribute [-instance] instDecidableEqProd
theorem solve_iff {S W : Type} {rel : S → W → Prop} {s : S} : (∃ w ∈ solve rel s, rel s w) ↔ ∃ w, rel s w :=
  ⟨fun ⟨w, h⟩ => ⟨w, h.2⟩, fun h => ⟨h.choose, by simp [solve, h], h.choose_spec⟩⟩
variable {F S W : Type} [Field F] [Fintype F] [AddCommGroup S] [Module F S] [AddCommGroup W] [Module F W] [Fintype W]
  (φ : W →ₗ[F] S) (κ : S → S)
theorem linear_lawful : (linear φ κ).Lawful 0 1 1 0 where
  refl _ := rfl
  start _ := rfl
  plain _ _ _ := trivial
  guesses _ _ := le_rfl
  prove _ _ _ _ := ⟨le_rfl, fun _ => trivial⟩
  verify _ _ := ⟨le_rfl, fun _ => trivial⟩
  simulate _ _ _ _ _ _ := trivial
theorem linear_complete : (linear φ κ).Complete (fun _ => unif F) fun _ => 0 := fun G RG E B q _ => by
  refine Env.pr_le_ofReal _ le_rfl ?_
  rw [rom_law_true, ENNReal.ofReal_zero]
  refine mean_le _ fun e _ => ((mean_ind_eq_zero _ _).2 fun r hr h => ?_).le
  obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  rw [lawWith_own] at hy
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  replace ha : a ∈ (lawWith (ro fun _ : S × S => unif F) (sample (unif W) >>= fun r => call (κ x.1.1, φ r) >>= fun c =>
    (fun c' => decide (φ (r + c • x.1.2) = φ r + c' • x.1.1)) <$> call (κ x.1.1, φ r)) x.2.2).support := ha
  simp only [mem_lawWith_seq, mem_lawWith_map, lawWith_call] at ha
  obtain ⟨r, -, c, hc, d, hd, rfl⟩ := ha
  have := (mem_ro _ hd).2 c.1 (by rw [(mem_ro _ hc).1, update_self])
  have e := h.2
  simp [this, h.1] at e

def eff (u T : S × S → Option F) : S × S → Option F := fun z => (u z).or (T z)
theorem linear_hides {γ : ℝ} (hγ : ∀ a, ((unif W).map φ a).toReal ≤ γ) :
    (linear φ κ).Hides (fun _ => unif F) fun q n => n * ((q + n) * γ) := fun G RG E B q n f => by
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (hγ 0)
  have no (u) : ¬ (linear φ κ).Hit u := fun ⟨_, _, _, _, h⟩ => List.not_mem_nil h
  have grow {T : Tab fun _ : S × S => F} {k} (h : T.size + (k + 1 : ℕ) ≤ (q + n : ℕ)) (z v) :
      Tab.size (update T z (some v)) + k ≤ (q + n : ℕ) :=
    le_trans (by push_cast; rw [add_comm (k : ℕ∞), ← add_assoc]; gcongr; exact Tab.size_update_le ..) h
  refine (linear φ κ).slack_le_of_steps E _ (by positivity) (Inv := fun k T u T' => T = eff u.2.1 T' ∧ T.size + k ≤ (q + n : ℕ))
    (fun _ u h => (no u h).elim) (fun k T u T' i => ⟨i.1, le_trans (by gcongr; omega) i.2⟩) (fun z k T u T' ⟨e, i⟩ => ?_)
    (fun s w k T u T' a ⟨e, i⟩ => ?_) f ⟨rfl, by simp [Tab.size, Tab.dom]⟩
  · unfold patched
    cases h : (linear φ κ).set u.2.1 z with
    | some v =>
      have h' : u.2.1 z = some v := h
      rw [ro_some _ (show T z = some v by simp [e, eff, h'])]
      exact .pure (.inr ⟨rfl, e, le_trans (by gcongr; omega) i⟩)
    | none =>
      have h' : u.2.1 z = none := h
      have up (v) : update T z (some v) = eff u.2.1 (update T' z (some v)) := funext fun y => by
        by_cases j : y = z
        · subst j; simp [eff, h']
        · simp [e, eff, j]
      simp only [Option.elim, lawWith_call]
      cases j : T' z with
      | some v =>
        rw [ro_some _ j, ro_some _ (show T z = some v by simp [e, eff, h', j])]
        exact .pure (.inr ⟨rfl, e, le_trans (by gcongr; omega) i⟩)
      | none =>
        rw [ro_none _ j, ro_none _ (show T z = none by simp [e, eff, h', j])]
        exact coupled_maps _ fun v _ => .inr ⟨rfl, up v, grow i z v⟩
  · intro A A' h1 hA
    have hs : φ w = s := a.1
    have a1 : lawWith (ro fun _ : S × S => unif F) ((linear φ κ).prove s w) T = (unif W).bind fun r =>
      (ro (fun _ : S × S => unif F) (κ s, φ r) T).bind fun x => .pure (some (φ r, r + x.1 • w), x.2) := rfl
    have a2 : mean (lawWith (ro fun _ : S × S => unif F) ((linear φ κ).simulate s u.2.1) T') A' = mean (unif W) fun z => mean (unif F)
        fun c => A' ((some (φ z - c • s, z), fun y => @ite _ (y = (κ s, φ z - c • s)) (instDecidableEqProd ..) (some c) (u.2.1 y)), T') :=
      (mean_bind ..).trans (mean_congr _ fun z _ => (mean_bind ..).trans (mean_congr _ fun c _ => mean_pure ..))
    simp only [a1, a2, mean_bind, mean_pure, one_mul]
    calc _ ≤ mean (unif W) fun r => mean (unif F) (fun c => A (some (φ r, r + c • w), update T (κ s, φ r) (some c))) +
          ind ((κ s, φ r) ∈ Tab.dom T) := mean_mono _ fun r _ => by
          by_cases j : T (κ s, φ r) = none
          · rw [ro_none _ j, mean_map]; exact le_self_add
          · exact (mean_le_one _ fun _ => h1 _).trans ((ind_pos j).symm ▸ le_add_self)
      _ ≤ _ := by
        rw [mean_add]
        refine add_le_add ?_ ?_
        · rw [mean_comm, mean_comm (unif W)]
          refine mean_mono _ fun c _ => ?_
          refine le_trans (mean_mono _ fun r _ => ?_) (mean_unif_equiv (Equiv.addRight (c • w)) _).le
          refine hA _ _ (.inr ?_)
          have : φ (r + c • w) - c • s = φ r := by simp [hs]
          simp only [Equiv.coe_addRight, this]
          refine ⟨trivial, funext fun y => ?_, grow i _ _⟩
          by_cases j : y = (κ s, φ r)
          · subst j; simp [eff]
          · simp [e, eff, j]
        · have := mean_ind_mem_le ((unif W).map fun r => (κ s, φ r)) (ε := .ofReal γ) (fun y => ?_) (Tab.dom T) (q + n)
            (le_self_add.trans i)
          · rw [mean_map] at this
            rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ENNReal.ofReal_natCast]; exact this
          · refine le_trans ?_ ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) g0).2 (hγ y.2))
            rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
            exact mean_ind_mono _ fun r _ h => congrArg Prod.snd h

/-- The system with any notion of sameness that follows from equal labels, or with no simulated proof. -/
theorem linear_extracts (hκ : ∀ s s', κ s = κ s' → ∃ d, φ d = s - s') :
    (linear φ κ).Extracts (fun _ => unif F) fun q _ m => (q + m) / Fintype.card F := fun G α RG E X q n m f => by
  let B (z : S × S) (c : F) := ∃ s, κ s = z.1 ∧ (¬ ∃ w, φ w = s) ∧ ∃ y, φ y = z.2 + c • s
  have := rom_rare E (fun _ => unif F) (B := B) (ε := 1 / Fintype.card F) (by positivity) (fun z => ?_)
    ((linear_lawful φ κ).ideal_calls true f) (A := (·.2.failed)) fun e r hr => ?_
  · simpa [simExt, div_eq_mul_inv] using this
  · refine (mean_unif_set {c | B z c} 1 (Set.encard_le_one_iff_subsingleton.2 ?_)).trans (by simp [ENNReal.ofReal_inv_of_pos, Fintype.card_pos])
    rintro c ⟨s, a, n, y, e⟩ c' ⟨s', a', -, y', e'⟩
    obtain ⟨d, hd⟩ := hκ s s' (a.trans a'.symm)
    by_contra j
    refine n ⟨(c - c')⁻¹ • (y - y' - c' • d), ?_⟩
    have : φ (y - y' - c' • d) = (c - c') • s := by simp only [map_sub, map_smul, e, e', hd]; module
    rw [map_smul, this, inv_smul_smul₀ (sub_ne_zero.2 j)]
  · refine (lawWith_serve_inv (Inv := fun (t : (linear φ κ).State) (u : E.σ × Tab fun _ : S × S => F) =>
      (∀ z, t.sim z ≠ none → ∃ s ∈ t.simulated, κ s = z.1) ∧ (t.failed → ∃ z v, u.2 z = some v ∧ B z v))
      (fun c t u i r hr => ?_) X (s := (linear φ κ).first) ⟨fun _ h => (h rfl).elim, False.elim⟩ r hr).2
    have k := lawWith_leaves ((linear φ κ).step true c t) u r hr
    have keep (h : t.failed) : ∃ z v, r.2.2 z = some v ∧ B z v := (i.2 h).imp fun z ⟨v, a, b⟩ => ⟨v, rom_keeps E _ _ a r hr, b⟩
    cases c with
    | other g => exact k ▸ ⟨i.1, keep⟩
    | hash z => exact ⟨k.1 ▸ k.2.1 ▸ i.1, k.2.2.2.1 ▸ keep⟩
    | guesses => exact k ▸ ⟨i.1, keep⟩
    | simulate s =>
      refine ⟨?_, k.2.2.2 ▸ keep⟩
      refine lawWith_leaves (P := fun r => ∀ z, r.2.sim z ≠ none → ∃ s ∈ r.2.simulated, κ s = z.1) (fun y c z h => ?_) u r hr
      by_cases j : z = (κ s, φ y - c • s)
      · exact ⟨s, List.mem_cons_self, j ▸ rfl⟩
      · obtain ⟨s', a, b⟩ := i.1 z ((if_neg j).symm.trans_ne h)
        exact ⟨s', List.mem_cons_of_mem _ a, b⟩
    | check s π =>
      refine ⟨k.1 ▸ k.2.1 ▸ i.1, fun h => ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
      rcases h with h | ⟨⟨ok, new⟩, h⟩
      · exact keep h
      have un : (linear φ κ).set t.sim (κ s, π.1) = none := by_contra fun j => (i.1 _ j).elim fun s' a => new s' a.1 a.2
      have : ((linear φ κ).verify s π).serve ((linear φ κ).query true) t =
          (fun r => (decide (φ π.2 = π.1 + r.1 • s), r.2)) <$> (linear φ κ).query true (κ s, π.1) t :=
        (serve_map ..).trans (by rw [serve_call])
      simp only [this, query, un, own_map, own_call, mem_lawWith_map, lawWith_call] at hx
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ⟨(κ s, π.1), b.1, by rw [(mem_ro _ hb).1, update_self], s, rfl, fun a => h (solve_iff (rel := fun s w => φ w = s).2 a), π.2, of_decide_eq_true ok⟩
theorem linear_holds : Linear := fun _ _ _ _ _ _ _ _ _ _ φ κ _ hγ hκ =>
  ⟨linear_lawful φ κ, linear_complete φ κ, linear_hides φ κ hγ, linear_extracts φ κ hκ⟩
end Vrf.Nizk.Witness
