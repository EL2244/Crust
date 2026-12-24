import Vrf.Ring.Proof.HonestBase
/-! # The members and their shadows as hosts -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal

/-- Two families of fixed functions as one. -/
def join {G E : Type} {RG : G → Type} {RE : E → Type} (g : (z : G) → RG z) (f : (e : E) → RE e) : (c : G ⊕ E) → Two RG RE c
  | .inl z => g z | .inr e => f e
theorem record_fst {Z α σ : Type} {V : Z → Type} (h : (z : Z) → σ → PMF (V z × σ)) (p : Prog Z V α) (L : Log V) (T : σ) :
    (lawWith h (record p L) T).map (fun r => (r.1.1, r.2)) = lawWith h p T := by
  rw [record, lawWith_serve, PMF.map_comp, ← lawWith_abs Prod.snd (h' := h) ?_ p (L, T)]
  · rfl
  · intro x s; simp only [lawWith_map, lawWith_call, PMF.map_comp]; exact PMF.map_id _

namespace Scheme
variable {W : Ideal.World} {K X M V Y E α : Type} {RE : E → Type} (S : Scheme W K X M V) {U : ℕ} (ω : W.Ω)
theorem fixed_close {h : (e : E) → Prog W.Z W.R (RE e)} {f : (e : E) → RE e} (e : ∀ x, fixed (W.g ω) (h x) = .pure (f x))
    (p : Prog (W.Z ⊕ E) (Two W.R RE) α) : fixed (W.g ω) (closeWorld h p) = fixed (join (W.g ω) f) p :=
  fixed_via (fun | .inl _ => rfl | .inr x => e x) p
theorem fixed_values (f : Fin U × Option X → V) (p : Prog (W.Z ⊕ Fin U × Option X) (Two W.R fun _ => V) α) :
    fixed (W.g ω) (withValues f p) = fixed (join (W.g ω) f) p :=
  fixed_via (fun | .inl _ => rfl | .inr _ => rfl) p

abbrev At := Ring.At S.Γ
variable (f : (e : E) → RE e) (watch : Bool)
/-- The simulated world, with the further calls answered by `f`. -/
def host := sim S.Γ S.ν (join (W.g ω) f) watch
def run (p : S.Sim E RE α) : PMF (α × S.At) := lawWith (S.host ω f watch) p (first₀ S.Γ)
theorem fixed_inside (p : S.Sim E RE α) : fixed (join (W.g ω) f) (S.inside watch p) = (S.run ω f watch p).map Prod.fst := by
  rw [inside, fixed_aside, lawWith_map, both_ideal]; simp only [PMF.map_comp]; rfl
theorem host_pub (c : Calc W α) (u : S.At) : lawWith (S.host ω f watch) (S.pub c.prog) u = .pure (c.val ω, u) :=
  lawWith_calc (h := S.host ω f watch) (fun z u => (lawWith_call _ _ u).trans (sim_other S.Γ S.ν (join (W.g ω) f) watch (.inl z) u)) c u
theorem host_further (e : E) (u : S.At) : lawWith (S.host ω f watch) (S.further e) u = .pure (f e, u) :=
  (lawWith_call ..).trans (sim_other ..)
theorem sim_close {h : (e : E) → Prog W.Z W.R (RE e)} (e : ∀ x, fixed (W.g ω) (h x) = .pure (f x)) (p : S.Sim E RE α)
    (u : S.At) : lawWith (sim S.Γ S.ν (W.g ω) watch) (S.close h p) u = lawWith (S.host ω f watch) p u := by
  rw [close, lawWith_via]; congr 1; funext c u
  rcases c with (z | x) | z | s | ⟨s, π⟩ | _
  · exact (lawWith_call ..).trans ((sim_other ..).trans (sim_other S.Γ S.ν (join (W.g ω) f) watch (.inl z) u).symm)
  · refine (lawWith_still (g := W.g ω) (h := sim S.Γ S.ν (W.g ω) watch)
      (fun z u => (lawWith_call _ _ u).trans (sim_other S.Γ S.ν (W.g ω) watch z u)) (h x) u).trans ?_
    rw [e, PMF.pure_map]; exact (sim_other S.Γ S.ν (join (W.g ω) f) watch (.inr x) u).symm
  · exact (lawWith_call ..).trans ((sim_hash ..).trans (sim_hash ..).symm)
  · exact (lawWith_call ..).trans ((sim_simulate ..).trans (sim_simulate ..).symm)
  · exact (lawWith_call ..).trans ((sim_check ..).trans (sim_check ..).symm)
  · exact (lawWith_call ..).trans ((sim_guesses ..).trans (sim_guesses S.Γ S.ν (join (W.g ω) f) watch u).symm)

/-! ## The shadows -/
variable (f : Fin U × Option X → V) (pk : Fin U → V)
/-- The shadows of the members as a host. -/
def shade (c : S.Ask U) (u : S.At) : PMF (c.Reply S × S.At) :=
  lawWith (S.host (RE := Vals U X V) ω f watch) (S.shadow pk c) u
theorem shade_world (z : W.Z) (u : S.At) : S.shade ω watch f pk (.world z) u = .pure (W.g ω z, u) := by
  simp only [shade, shadow, pub, via_call]; exact (lawWith_call ..).trans (sim_other ..)
theorem shade_hash (z : S.Z) (u : S.At) : S.shade ω watch f pk (.hash z) u = under (ro S.ν) (S.Γ.query watch) z u :=
  (lawWith_call ..).trans (sim_hash ..)
theorem shade_value (i : Fin U) (x : X) (u : S.At) : S.shade ω watch f pk (.value i x) u = .pure (f (i, some x), u) :=
  S.host_further ..
theorem shade_prove (i : Fin U) (root p x m) (u : S.At) : S.shade ω watch f pk (.prove i root p x m) u =
    if (S.T.opens root p (pk i)).val ω then
      (S.host (RE := Vals U X V) ω f watch (.simulate (⟨root, x, m, f (i, some x)⟩, (S.inst ⟨root, x, m, f (i, some x)⟩).val ω)) u).map
        fun r => (some (f (i, some x), r.1), r.2)
    else .pure (none, u) := by
  simp only [shade, shadow, lawWith_seq, host_pub, PMF.pure_bind]
  split
  · simp only [lawWith_seq, host_pub, host_further, PMF.pure_bind, lawWith_map, lawWith_call]
  · rfl
theorem run_simulated (A : S.Attacker U α) (u : S.At) :
    lawWith (S.host (RE := Vals U X V) ω f watch) (S.simulated A) u =
      (lawWith (S.shade ω watch f fun i => f (i, none)) (A fun i => f (i, none)) u).map
        fun r => ((fun i => f (i, none), r.1), r.2) := by
  rw [simulated, lawWith_seq, lawWith_each (v := fun i => f (i, none)) fun i => S.host_further .., PMF.pure_bind,
    lawWith_map, lawWith_via]
  rfl
/-- Some guess opens an honest public key. -/
def Opened (u : S.At) : Prop :=
  ∃ i, pk i ∈ (u.1.asked.flatMap (S.Γ.guess u.1.sim)).map fun g => (S.F (S.keyOf g.2) none).val ω
theorem run_opened (u : S.At) :
    lawWith (S.host (RE := Vals U X V) ω f watch) (S.opened pk) u = .pure (S.Opened ω pk u, u) := by
  rw [opened, lawWith_seq, lawWith_call, host, sim_guesses, PMF.pure_bind, lawWith_map]
  exact (congrArg _ (lawWith_forEach (v := fun g : (S.St × S.C) × S.G => (S.F (S.keyOf g.2) none).val ω)
    (fun g => S.host_pub ω (RE := Vals U X V) f watch _ u) _)).trans (PMF.pure_map ..)
/-- What the shadows answer does not depend on the lists that are kept. -/
theorem shade_watch (p : S.Asks U α) :
    (lawWith (S.shade ω true f pk) p (first₀ S.Γ)).map Prod.fst = (lawWith (S.shade ω false f pk) p (first₀ S.Γ)).map Prod.fst := by
  let abs (u : S.At) := (u.1.sim, u.2)
  let h (c : S.Ask U) (v : S.Γ.σ × Tab S.RZ) :=
    (S.shade ω false f pk c (⟨v.1, [], [], [], False, False⟩, v.2)).map fun r => (r.1, abs r.2)
  have e (b : Bool) (c : S.Ask U) (u : S.At) : (S.shade ω b f pk c u).map (fun r => (r.1, abs r.2)) = h c (abs u) := by
    rcases c with z | z | ⟨i, x⟩ | ⟨i, root, p, x, m⟩
    · simp only [h, shade_world, PMF.pure_map]; rfl
    · simp only [h, shade_hash, under, System.query, abs]
      split <;> cases b <;> simp only [lawWith_pure, lawWith_map, PMF.pure_map, PMF.map_comp] <;> rfl
    · simp only [h, shade_value, PMF.pure_map]; rfl
    · simp only [h, shade_prove]
      split
      · simp only [host, sim_simulate, PMF.map_comp, abs]
        have k (L) (g : (Option S.Pf × S.Γ.σ) × Tab S.RZ → Option (V × Option S.Pf) × S.Γ.σ × Tab S.RZ) (p T) :
            (lawWith (ro S.ν) (record p L) T).map (fun r => g (r.1.1, r.2)) = (lawWith (ro S.ν) p T).map g := by
          rw [← record_fst _ p L, PMF.map_comp]; rfl
        exact (k _ (fun r => (some (f (i, some x), r.1.1), r.1.2, r.2)) _ _).trans (k _ _ _ _).symm
      · simp only [PMF.pure_map]; rfl
  have k (b) : (lawWith (S.shade ω b f pk) p (first₀ S.Γ)).map Prod.fst = (lawWith h p (abs (first₀ S.Γ))).map Prod.fst := by
    rw [← lawWith_abs abs (e b), PMF.map_comp]; rfl
  rw [k, k]
end Scheme
end Vrf.Ring
