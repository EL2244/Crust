import Vrf.Vole.AesHide.Proof.Quantum.Write
/-! # The five digests are new when their proof is made -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
variable {P : Params}

def earlier (a : ℕ) (D : Five) : Fin 5 → Option Dg := fun i => if i.val < a then some (D i) else none
def freshDigest (b : ℕ) (D : Five) (c : Place P) : Prop := ∃ i : Fin 5, i.val < b ∧ region i (D i) c
theorem early_update (t : Fin 5) (D : Five) (v) : earlier (t + 1) (update D t v) = update (earlier t D) t (some v) := by
  funext i
  by_cases e : i = t
  · subst e; simp [earlier]
  · have : i.val ≠ t.val := fun h => e (Fin.ext h)
    simp only [earlier, update_of_ne e, show i.val < t + 1 ↔ i.val < t by omega]
theorem fresh_update (t : Fin 5) (D : Five) (v) (c : Place P) : freshDigest t (update D t v) c ↔ freshDigest t D c :=
  exists_congr fun i => and_congr_right fun h => by rw [update_of_ne (Fin.ne_of_val_ne h.ne)]
theorem fresh_succ (t : Fin 5) (D : Five) (v) (c : Place P) : freshDigest t D c ∨ region t v c ↔ freshDigest (t + 1) (update D t v) c := by
  constructor
  · rintro (⟨i, h, r⟩ | r)
    · exact ⟨i, by omega, by rwa [update_of_ne (Fin.ne_of_val_ne h.ne)]⟩
    · exact ⟨t, by omega, by rwa [update_self]⟩
  · rintro ⟨i, h, r⟩
    by_cases e : i = t
    · subst e; exact .inr (by rwa [update_self] at r)
    · have : i.val ≠ t.val := fun h => e (Fin.ext h)
      exact .inl ⟨i, by omega, by rwa [update_of_ne e] at r⟩
theorem mean_five (t : Fin 5) (f : Five → ℝ≥0∞) :
    (mean (unif Five) fun D => mean (unif Dg) fun v => f (update D t v)) = mean (unif Five) f := by
  simpa only [mean_const] using mean_invol (fun x : Five × Dg => (update x.1 t x.2, x.1 t)) (fun x => by simp) fun x => f x.1
/-- The prover asks for digest number t at one point, which starts with an earlier digest. -/
theorem once (t : Fin 5) (ht : t ≠ 0) (D : Five) (v) (u : Ω P) (s : P.St) (w) :
    let T := trace (tab (cover (update (earlier t D) t (some v)) u)) ((ops P).prove (say s) w)
    ∀ e ∈ T, linkOf e.1 = some t → (∀ e' ∈ T, linkOf e'.1 = some t → e'.1 = e.1) ∧ ∀ z, e.1 = .inl z → freshDigest t D (.inl z) := by
  obtain ⟨δ, d, y, a, b, α, β, a', a0, H⟩ := mem_prove (tab (cover (update (earlier t D) t (some v)) u)) s w
  intro T e m k
  have h := H e m
  refine ⟨fun e' m' k' => ?_, fun z c => ?_⟩
  · rcases h with h | h | h | h | h | h <;> rw [h] at k <;> cases k <;>
      rcases H e' m' with h' | h' | h' | h' | h' | h' <;> rw [h'] at k' <;> first | cases k'; done | exact h'.trans h.symm
  · rw [c] at h k
    rcases h with h | h | h | h | h | h
    · rw [h] at k; cases k
    all_goals cases h; cases k
    · exact (ht rfl).elim
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨2, by decide, rfl, rfl⟩
    · exact ⟨3, by decide, rfl, rfl⟩
/-- The digest that a place starts with. -/
def owner : Z P → Option Dg
  | .inl (.coins σ _) => some σ | .inl (.first σ ..) => some σ | .inl (.second h ..) => some h | .inl (.third h ..) => some h
  | .inl (.delta h _) => some h | .inr (.inr x) => some x.1 | _ => none
theorem tab_patch {t : Fin 5} {x : Dg} {z : Z P} (h : x ∉ owner z) (B u : Ω P) : tab (patch (region t x) B u) z = tab u z := by
  rcases z with z | z | z
  · cases z <;> simp_all [tab, patch, region, owner]
  · simp [tab, patch, region]
  · simp_all [tab, patch, region, owner]

variable [Fintype (Pt P)]
theorem mean_dig (a b s w) (u : Ω P) (f) : mean (dig a b s w u) f = mean (unif Five) fun D => mean (unif (Ω P)) fun B =>
    f (runW (earlier a D) ((ops P).prove (say s) w) (patch (freshDigest b D) B u)) := by
  simp only [dig, mean_bind, mean_map]; rfl
theorem dig_write (t : Fin 5) (ht : t ≠ 0) : dig (P := P) t t = dig (t + 1) t := by
  funext s w u
  refine ext_mean fun f => ?_
  rw [mean_dig, mean_dig]
  refine .trans (mean_congr _ fun D _ => ?_) (mean_five t _)
  rw [write (t := t) (by simp [earlier]) _ _ u (fun v B => once t ht D v _ s w), mean_comm]
  simp only [early_update, patch_congr _ _ (fresh_update t D _)]
/-- The rest of a request, once digest number t is x. -/
def given (t : Fin 5) (s : P.St) (w : Bits P.S.Wit) (x : Dg) (u : Ω P) : PMF (Option (Proof (ops P)) × Ω P) :=
  (unif Five).bind fun D => (unif (Ω P)).bind fun B =>
    .pure (runW (earlier (t + 1) (update D t x)) ((ops P).prove (say s) w) (patch (freshDigest t D) B u))
theorem given_left (t : Fin 5) (s w) (u : Ω P) : dig (t + 1) t s w u = (unif Dg).bind fun x => given t s w x u := by
  refine ext_mean fun f => ?_
  rw [mean_dig, ← mean_five t, mean_comm]
  simp only [given, mean_bind, mean_pure, patch_congr _ _ (fresh_update t _ _)]
theorem given_right (t : Fin 5) (s w) (u : Ω P) : dig (t + 1) (t + 1) s w u = (unif Dg).bind fun x =>
    ((unif (Ω P)).map (patch (region t x) · 1)).bind fun ρ => given t s w x (u * ρ) := by
  refine ext_mean fun f => ?_
  rw [mean_dig, ← mean_five t, mean_comm]
  simp only [mean_bind, mean_map]
  refine mean_congr _ fun x _ => ?_
  rw [mean_patch_right (region t x) u fun v => mean (given t s w x v) f]
  simp only [given, mean_bind, mean_pure]
  rw [mean_comm (unif (Ω P))]
  refine mean_congr _ fun D _ => ?_
  rw [mean_comm, mean_patch_patch (freshDigest t D) (region t x) u fun v => f (runW _ _ v)]
  simp only [patch_congr _ _ (fresh_succ t D x)]
theorem rare_patch (t : Fin 5) (u : Ω P) (z) : mean (unif Dg) (fun x => mean ((unif (Ω P)).map (patch (region t x) · 1)) fun ρ =>
    ind (tab (u * ρ) z ≠ tab u z)) ≤ .ofReal (1 / 2 ^ 256) := by
  refine le_trans (mean_mono _ fun x _ => ?_) ((Late.Drawn.one_of (owner z)).trans_eq (by rw [card_Dg]; norm_num))
  rw [mean_map]
  exact mean_le _ fun B _ => ind_mono fun h => by_contra fun n => h (by rw [patch_right, tab_patch n])

theorem digests (st : Step) : Digests := by
  intro P _ G RG _ side wit p j q d h n ok _ _ _ pl
  have nv : 3 * (2 ^ 33 + 148 + 2 * nvHide P) ≤ npHide P := by unfold npHide; omega
  have step (t : Fin 5) := st G (Z P) P.St (Proof (ops P)) Dg (Ω P) RG (V P) side tab (unif Dg)
    (fun x => (unif (Ω P)).map (patch (region t x) · 1)) (fun s => (wit s).isSome) (fun s => given t s ((wit s).getD 0)) bare p
    j q d h n (npHide P) (1 / 2 ^ 256) (by positivity) local_tab
    (fun s x => Moves.draw _ fun D => moves_patch _ ((moves_runW _ (cost_prove ok s _)).mono nv))
    (fun s => (moves_bare s).mono (by omega)) pl (rare_patch t)
  simp only [← given_left, ← given_right, ← serving_eq, ← mul_div_assoc, mul_one] at step
  have e1 := dig_write (P := P) 1 (by decide); have e2 := dig_write (P := P) 2 (by decide)
  have e3 := dig_write (P := P) 3 (by decide); have e4 := dig_write (P := P) 4 (by decide)
  have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3; have s4 := step 4
  rw [← e1] at s1; rw [← e2] at s2; rw [← e3] at s3; rw [← e4] at s4
  replace s0 := abs_le.1 s0; replace s1 := abs_le.1 s1; replace s2 := abs_le.1 s2; replace s3 := abs_le.1 s3; replace s4 := abs_le.1 s4
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    Nat.reduceAdd] at s0 s1 s2 s3 s4
  exact abs_le.2 ⟨by linarith [s0.1, s1.1, s2.1, s3.1, s4.1], by linarith [s0.2, s1.2, s2.2, s3.2, s4.2]⟩
end Vrf.Vole.Cipher
