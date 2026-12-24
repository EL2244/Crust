import Vrf.Ring.Statement.Shared
import Vrf.Ring.Proof.Hidden
import Vrf.Ring.Proof.HonestClaim
/-! # One host for the ideal world of part 3, for the simulator's game, and for the game between them -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
theorem beside_up {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → PMF (R x × σ)) (g : (z : Z) → V z)
    (p : Prog Q R α) (s : σ) : lawWith (beside h g) (up p) s = lawWith h p s := by
  rw [up, lawWith_via]; congr 1; funext x s; exact lawWith_call ..
section Game
variable {Q σ α : Type} {R : Q → Type} {S : Core.Ring Q R} {n : ℕ} (M : S.Blind n) (μ : PMF S.Out)
  (h : (x : Q) → σ → PMF (R x × σ)) (t : (z : M.Z) → M.V z) (y : Fin n × S.In → S.Out)
theorem game_up {k : (c : Q ⊕ M.Z) → Prog (Q ⊕ M.Z ⊕ Fin n × S.In) (Two R (Two M.V fun _ => S.Out)) (Two R M.V c)}
    (e : ∀ x, k (.inl x) = call (R := Two R (Two M.V fun _ => S.Out)) (.inl x))
    (e' : ∀ z, k (.inr z) = call (R := Two R (Two M.V fun _ => S.Out)) (.inr (.inl z))) (p : Prog _ (Two R M.V) α) (s : σ) :
    lawWith (beside (V := Two M.V fun _ => S.Out) h (join t y)) (p.via k) s = lawWith (beside h t) p s := by
  rw [lawWith_via]; congr 1; funext c T
  rcases c with x | z
  · rw [e]; exact lawWith_call ..
  · rw [e']; exact lawWith_call ..
theorem game_oracle (x : Q) (u : ((Fin n → S.PK) × M.τ) × σ) :
    under (beside (V := Two M.V fun _ => S.Out) h (join t y)) (M.game μ).host (.inl x) u =
      (lawWith (beside h t) (M.oracle x u.1.2) u.2).map fun r => (r.1.1, (u.1.1, r.1.2), r.2) :=
  (congrArg _ ((lawWith_map ..).trans (congrArg _ (game_up M h t y (fun _ => rfl) (fun _ => rfl) ..)))).trans (PMF.map_comp ..)
theorem game_output (e) (u : ((Fin n → S.PK) × M.τ) × σ) :
    under (beside (V := Two M.V fun _ => S.Out) h (join t y)) (M.game μ).host (.inr (.output e)) u = .pure (some (y e), u) :=
  (congrArg _ ((lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..)
theorem game_prove (i l x m a) (u : ((Fin n → S.PK) × M.τ) × σ) :
    under (beside (V := Two M.V fun _ => S.Out) h (join t y)) (M.game μ).host (.inr (.act (.prove i l x m a))) u =
      if u.1.1 i ∈ l then (lawWith (beside h t) (M.prove l x m a (y (i, x)) u.1.2) u.2).map fun r =>
        (some (some r.1.1.1, r.1.1.2), (u.1.1, r.1.2), r.2) else .pure (none, u) := by
  show (lawWith _ (if u.1.1 i ∈ l then _ else _) _).map _ = _
  by_cases e : u.1.1 i ∈ l
  · rw [if_pos e]; erw [if_pos e, lawWith_call_seq]
    erw [PMF.pure_bind, lawWith_seq, game_up M h t y (fun _ => rfl) (fun _ => rfl), PMF.map_bind]
    exact congrArg _ (funext fun r => PMF.pure_map ..)
  · rw [if_neg e]; erw [if_neg e]; exact PMF.pure_map ..
theorem game_first (s : σ) : lawWith (beside (V := Two M.V fun _ => S.Out) h (join t y)) ((M.game μ).first ()) s =
    (lawWith (beside h t) M.start s).map fun r => ((r.1.1, r.1), r.2) :=
  (lawWith_map ..).trans (congrArg _ (game_up M h t y (fun _ => rfl) (fun _ => rfl) ..))
end Game
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} (L : S.Listed) {U : ℕ} (ω : W.Ω)
  [Fintype K] [Nonempty K]
abbrev Listed.Call (Y : Type) (U : ℕ) := ((W.Z ⊕ S.Z) ⊕ X × V) ⊕ ((L.vrf Y).system U false).Ask
abbrev Listed.Answer : L.Call Y U → Type := Two (S.Hashes Y) ((L.vrf Y).system U false).Reply
/-- The entries whose outputs were asked for, those whose values were shown, and the simulated world. -/
abbrev Mid (S : Scheme W K X M V) (U : ℕ) := List (Fin U × X) × List (Fin U × X) × S.At
def simul (s : S.St) (u : S.At) : PMF (Option S.Pf × S.At) :=
  (lawWith (ro S.ν) (record (S.Γ.simulate (s, (S.inst s).val ω) u.1.sim) u.1.log) u.2).map fun r =>
    (r.1.1.1, { u.1 with sim := r.1.1.2, simulated := (s, (S.inst s).val ω) :: u.1.simulated, log := r.1.2 }, r.2)
variable (pk : Fin U → V) (val : Fin U × X → V) (y : Fin U × X → Y) (hash : List (Fin U × X) → X × V → Y)
/-- Values from `val`, outputs from `y`, and the outer hash from `hash`, which reads the list of shown entries. -/
def Listed.model : (c : L.Call Y U) → S.Mid U → PMF (L.Answer c × S.Mid U)
  | .inl (.inl (.inl z)), s => .pure (W.g ω z, s)
  | .inl (.inl (.inr z)), s => (under (ro S.ν) (S.Γ.query false) z s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)
  | .inl (.inr a), s => .pure (hash s.2.1 a, s)
  | .inr (.output e), s => .pure (some (y e), e :: s.1, s.2)
  | .inr (.act (.prove i l x m _)), s => if pk i ∈ l then (L.ring l).elim (.pure (some (some none, ()), s)) fun g =>
      (simul ω ⟨(S.T.root g).val ω, x, m, val (i, x)⟩ s.2.2).map fun r =>
        (some (some (r.1.map (val (i, x), ·)), ()), s.1, (i, x) :: s.2.1, r.2)
    else .pure (none, s)
  | .inr (.act (.corrupt _)), s => .pure (none, s)
  | .inr (.peek p), _ => p.elim

/-- The ideal world of part 3, with the outer hash drawn whole. -/
theorem Listed.relay_model (f : Fin U × Option X → V) (H : X × V → Y) (c : L.Call Y U) (s : S.Mid U) :
    (L.model ω pk (fun e => f (e.1, some e.2)) (fun e => H (e.2, f (e.1, some e.2))) (fun _ => H) c s).map
      (fun r => (r.1, r.2.2.2)) = lawWith (beside (S.shade ω false f pk) H) (L.relay pk c) s.2.2 := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  · simp only [model, relay, beside_up, lawWith_call, shade_world, PMF.pure_map]
  · simp only [model, relay, beside_up, lawWith_call, shade_hash, PMF.map_comp]; exact PMF.map_id _
  · simp only [model, relay, lawWith_call, beside, PMF.pure_map]
  · simp only [model, relay, lawWith_seq, beside_up, lawWith_call, shade_value, PMF.pure_bind, lawWith_map, beside, PMF.pure_map]
  · simp only [model, relay]
    split
    · rename_i h
      rcases e : L.ring l with _ | g
      · simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]
      · simp only [Option.elim, lawWith_map, beside_up, lawWith_seq, shade_up, PMF.pure_bind, lawWith_call, shade_prove,
          if_pos (L.finds ω l g _ e h), host, sim_simulate, simul, PMF.map_comp, PMF.bind_map, lawWith_pure]
        rw [PMF.map_bind]; simp only [Function.comp, PMF.pure_map]; rfl
    · exact PMF.pure_map ..
  · exact PMF.pure_map ..

/-- The outer hash with the outputs written at the values that were shown. -/
def written (b : X × V → Y) (D : List (Fin U × X)) (a : X × V) : Y := (D.find? fun e => (e.2, val e) = a).elim (b a) y
variable [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
variable (b : X × V → Y) (t : X × Y → V)
/-- All oracles of the simulator's game. -/
abbrev Listed.floor := beside (V := Two (L.blind Y U).V fun _ : Fin U × X => Y) (beside (both (W.g ω) S.ν) b) (join t y)
def Listed.seen (s : S.Mid U) : ((Fin U → V) × (L.blind Y U).τ) × Tab S.RZ :=
  ((pk, s.2.2.1.sim, s.2.1.map fun e => ((e.2, t (e.2, y e)), y e)), s.2.2.2)
theorem Listed.blind_model (c : L.Call Y U) (s : S.Mid U) :
    (L.model ω pk (fun e => t (e.2, y e)) y (written (fun e => t (e.2, y e)) y b) c s).map
      (fun r => (r.1, L.seen pk y t r.2)) = under (L.floor ω y b t) ((L.blind Y U).game (unif Y)).host c (L.seen pk y t s) := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  · refine Eq.trans ?_ (game_oracle (L.blind Y U) (unif Y) (beside (both (W.g ω) S.ν) b) t y (.inl (.inl z)) (L.seen pk y t s)).symm
    simp only [model, blind, below, lawWith_map, beside_up, both_up, fixed, call, PMF.pure_map]; rfl
  · refine Eq.trans ?_ (game_oracle (L.blind Y U) (unif Y) (beside (both (W.g ω) S.ν) b) t y (.inl (.inr z)) (L.seen pk y t s)).symm
    simp only [model, blind, under, System.query, seen]
    rcases S.Γ.set s.2.2.1.sim z with _ | v
    · simp only [Option.elim, below, lawWith_map, beside_up, both_own, PMF.map_comp]; rfl
    · simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]; rfl
  · refine Eq.trans ?_ (game_oracle (L.blind Y U) (unif Y) (beside (both (W.g ω) S.ν) b) t y (.inr a) (L.seen pk y t s)).symm
    simp only [model, blind, seen, written, List.find?_map, PMF.pure_map]
    show _ = PMF.map _ (lawWith _ (_ <$> Option.elim (Option.map _ (List.find? (fun e => decide ((e.2, t (e.2, y e)) = a)) s.2.1)) _ _) _)
    rcases List.find? (fun e => decide ((e.2, t (e.2, y e)) = a)) s.2.1 with _ | e
    · simp only [Option.map, Option.elim, lawWith_map, beside_up, out, lawWith_call, beside, PMF.pure_map]
    · simp only [Option.map, Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]
  · exact (PMF.pure_map ..).trans (game_output (L.blind Y U) (unif Y) (beside (both (W.g ω) S.ν) b) t y e (L.seen pk y t s)).symm
  · refine Eq.trans ?_ (game_prove (L.blind Y U) (unif Y) (beside (both (W.g ω) S.ν) b) t y i l x m a (L.seen pk y t s)).symm
    simp only [model, seen, blind]
    split <;> rename_i h
    · erw [if_pos h]
      rcases L.ring l with _ | g
      · simp only [Option.elim, lawWith_pure, PMF.pure_map]
      · simp only [Option.elim, lawWith_seq, lawWith_call, beside, PMF.pure_bind, below, beside_up, both_up, Calc.runs,
          PMF.pure_map, both_own, simul, PMF.map_comp, lawWith_pure]
        rw [← record_fst _ (S.Γ.simulate _ _) s.2.2.1.log, PMF.bind_map, PMF.map_bind]
        simp only [Function.comp, PMF.pure_map]; rfl
    · erw [if_neg h]; exact PMF.pure_map ..
  · refine (PMF.pure_map ..).trans (Eq.symm ?_)
    show (PMF.pure ((none, (L.seen pk y t s).1), (L.seen pk y t s).2)).map _ = _
    exact PMF.pure_map ..
end Scheme
end Vrf.Ring
