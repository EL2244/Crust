import Vrf.Symmetric.ManyCrate.Proof.Desk
import Vrf.Vole.AesHide.Proof.Quantum.Padded
/-! # Against the simulator, the player is the predictor in its game -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {In : Type} {u : Setting} {N : ℕ} {α : Type} [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] {ν : ℕ}
  (side : Table (Ans expand In)) (ω : Ω (params In u)) (sd : Fin N → Math.Bits 128) (k : Fin N → Key) (a : Fin N × In → Padded.Pads (params In u))

def wrong : Padded.Call (params In u) (Hash In) → Bool | .inl (.inr s) => decide (¬ ∃ i, holder sd s.pk.1 = some i ∧ Valid s (k i)) | _ => false
abbrev owner (c) (s : (probed In u N).State) := fixed (Math.join side (tab ω)) ((probed In u N).host c s)
def padOf (s : St In) : Padded.Pads (params In u) := (holder sd s.pk.1).elim 0 fun i => a (i, s.x)
abbrev answers := Padded.replies (wit (u := u) sd k) (padOf sd a)
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem owner_left (p : World (Ans expand In) (V (params In u)) α) (s : (probed In u N).State) :
    lawWith (owner side ω) (left p) s = (fixed (Math.join side (tab ω)) p).map (·, s) := by
  induction p with
  | ret => exact (PMF.pure_map (·, s) _).symm
  | draw l f ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask c f ih => exact (PMF.pure_bind ..).trans (ih _)
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem owner_trials (pk l) (p : Padded.Sim (params In u) (Ans expand In) α) (h : Law.Calls (wrong sd k) p 0) :
    lawWith (owner side ω) (p.via (trials sd)) (pk, (k, a), l) = (fixed (Math.join side (tab ω)) (p.via (answers sd k a))).map (·, pk, (k, a), l) := by
  have one (c) (hc : wrong sd k c = false) : lawWith (owner side ω) (trials sd c) (pk, (k, a), l) =
      (fixed (Math.join side (tab ω)) (answers sd k a c)).map (·, pk, (k, a), l) := by
    rcases c with (c | s) | (g | g)
    · exact owner_left side ω (call c) _
    · obtain ⟨i, hi, this⟩ : ∃ i, holder sd s.pk.1 = some i ∧ Valid s (k i) := by simpa [wrong] using hc
      simp only [answers, Padded.replies, wit, hi, Option.bind_some, if_pos this]; exact (PMF.pure_map (·, pk, (k, a), l) true).symm
    · refine .trans ?_ (PMF.pure_map ..).symm
      obtain hh | ⟨i, hh⟩ := Option.eq_none_or_eq_some (holder sd g.1.pk.1) <;>
        simp only [trials, padOf, Padded.Trial.st, hh, Option.elim_none, Option.elim_some, Option.bind_none, Option.bind_some]
      · rfl
      refine (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) ?_)))
      by_cases v : Valid g.1 (k i) <;> by_cases e : offset (k i) = g.2 <;>
        simp [v, e, Padded.Trial.Passes, show witness g.1 (k i) ∘ Sum.inl = g.2 ↔ offset (k i) = g.2 by rw [head_witness]]
    · refine .trans ?_ (PMF.pure_map ..).symm
      obtain hh | ⟨i, hh⟩ := Option.eq_none_or_eq_some (holder sd g.1.pk.1) <;>
        simp only [trials, padOf, Padded.Trial.st, hh, Option.elim_none, Option.elim_some, Option.bind_none, Option.bind_some]
      · rfl
      refine (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) ?_)))
      by_cases v : Valid g.1 (k i) <;> by_cases e : a (i, g.1.x) g.2.1 + g.2.2.1 (witness g.1 (k i)) = g.2.2.2 <;>
        simp [v, e, Padded.Trial.Passes]
  induction p with
  | ret => exact (PMF.pure_map (·, pk, (k, a), l) _).symm
  | draw l f ih => exact ext_mean fun φ => (mean_bind ..).trans ((mean_congr _ fun b hb => by rw [ih b (h b hb), mean_map]).trans
      ((mean_map ..).trans (mean_bind ..)).symm)
  | ask c f ih =>
    refine (lawWith_bind ..).trans (.trans ?_ (congrArg _ (fixed_bind ..).symm))
    rw [one c (by have := h.1; simpa using this), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r (lawCalls_mono (h.2 r) (Nat.sub_le ..)))
omit [Fintype In] [Fintype (St In)] in
theorem right_calls (hν : 0 < ν) : (∀ z l, Law.Calls (wrong sd k) (Cipher.Padded.host (P := params In u) (RG := Ans expand In) ν (.hash z) l) 0) ∧
    ∀ s l, (∃ i, holder sd s.pk.1 = some i ∧ Valid s (k i)) → Law.Calls (wrong sd k) (Cipher.Padded.host (P := params In u) (RG := Ans expand In) ν (.prove s ()) l) 0 := by
  have rd (l z) : Reads Padded.onOracle (wrong sd k) (Padded.answer (P := params In u) (RG := Ans expand In) ν l z) 0 :=
    reads_mono (Padded.reads_answer (c := 0) (e := 0) (fun _ => le_rfl) (fun _ => le_rfl) l ν z (.inl hν)) (by have := price_eq 0 0 ν; omega)
  refine ⟨fun z l => lawCalls_map _ (reads_calls (rd l z)), fun s l v => ?_⟩
  unfold Cipher.Padded.host
  dsimp only
  split
  · trivial
  · refine lawCalls_bind (a := 0) (b := 0) (fun _ _ => trivial) fun σ => lawCalls_bind (a := 0) (b := 0) ?_ fun _ => trivial
    refine lawCalls_bind (a := 0) (b := 0) (Hop.calls_call _ (by simp only [wrong, v, not_true, decide_false]; rfl)) fun r => ?_
    split; exacts [lawCalls_mono (Padded.calls_keep rd l s σ) (by simp), trivial]
abbrev simHost' (ν : ℕ) (c) (l : Shelf (params In u)) := fixed (Math.join side (tab ω)) ((Cipher.Padded.host ν c l).via (answers sd k a))
omit [Fintype (St In)] in
theorem back_eq (hν : 0 < ν) (n pk d) (hs : sd = fun i => (pk i).1) (inj : Injective sd) (ok : ∀ e, Valid (st side k pk d e) (k e.1))
    (p : Prog _ (Inner In u N) (List ((Fin N × In) × Block))) :
    mean (lawWith (fun c (τ : List (Fin N × In) × Shelf (params In u)) => (lawWith (simHost' side ω sd k a ν) (desk k pk d c τ.1) τ.2).map
        fun r => (r.1.1, r.1.2, r.2)) p ([], [])) (fun r => ind (Wins n k pk side r.1 r.2.1)) =
      mean (lawWith (owner side ω) (Prod.fst <$> p.serve (back pk ν d) []) (pk, (k, a), [])) fun r =>
        mean (fixed (Math.join side (tab ω)) ((probed In u N).predicts n r.1 r.2)) ind := by
  rw [lawWith_map, mean_map, lawWith_serve, mean_map]
  refine mean_rel (fun (τ : List (Fin N × In) × Shelf (params In u)) (v : Shelf (params In u) × (probed In u N).State) => τ.2 = v.1 ∧ v.2 = (pk, (k, a), v.2.2.2) ∧
    ∀ x, x ∈ τ.1 ↔ ∃ r, ⟨.output x, r⟩ ∈ v.2.2.2) ?_ p ⟨rfl, rfl, by simp⟩ ?_
  · rintro c ⟨X, l⟩ ⟨l', pk', ka, lg⟩ ⟨e₀, e, i⟩ φ φ' h
    obtain rfl : l = l' := e₀
    rw [e]; dsimp only at i ⊢; clear e
    simp only [mean_map]
    rcases c with (g | z) | (x | g)
    · simp only [desk, back, lawWith_map, lifts, lawWith_call, mean_map]
      erw [owner_left]
      exact (mean_pure ..).trans ((h _ _ (_, pk, (k, a), lg) ⟨rfl, rfl, i⟩).trans (Eq.symm ((mean_map ..).trans (mean_pure (side g) fun v => φ' (v, l, pk, (k, a), lg)))))
    · simp only [desk, back, ← hs, lawWith_map, lifts, lawWith_call, mean_map, owner_trials side ω sd k a _ _ _ ((right_calls sd k hν).1 z l)]
      exact mean_congr _ fun r _ => h _ _ (_, pk, (k, a), lg) ⟨rfl, rfl, i⟩
    · have e₁ : simHost' side ω sd k a ν (.other (.inr (pk x.1, x.2))) l = .pure (side (.inr (pk x.1, x.2)), l) := rfl
      have e₂ : owner side ω (.inr (.output x)) (pk, (k, a), lg) = .pure (some (st side k pk d x).y, pk, (k, a), ⟨.output x, some (st side k pk d x).y⟩ :: lg) := rfl
      have e₃ (y) (s : (probed In u N).State) : lawWith (owner side ω) (left (left ((frameOf In u).claim (pk x.1) (d x.1) x.2 y))) s =
        .pure (⟨pk x.1, x.2, y, d x.1, side (.inr (pk x.1, x.2)), ()⟩, s) := (owner_left ..).trans (PMF.pure_map ..)
      simp only [desk, back, ← hs, pointOf, lawWith_call_seq, e₁, PMF.pure_bind, lawWith_map, lawWith_call, mean_map]
      erw [lawWith_seq, ask, lawWith_call, e₂, PMF.pure_bind, lawWith_seq, e₃, PMF.pure_bind, lawWith_map,
        owner_trials side ω sd k a _ _ _ ((right_calls sd k hν).2 _ l ⟨x.1, (congrArg (holder sd) (congrFun hs x.1).symm).trans (holder_self inj x.1), ok x⟩)]
      simp only [mean_map]
      exact mean_congr _ fun r _ => h _ _ (_, pk, (k, a), _) ⟨rfl, rfl, fun x' => by
        simp only [List.mem_cons, i, exists_or]
        exact or_congr_left ⟨fun e => ⟨_, by rw [e]⟩, fun ⟨_, e⟩ => by cases e; rfl⟩⟩
    · simp only [desk, back, pointOf, ask, lawWith_map, lawWith_call, mean_map]
      have e₂ : lawWith (owner side ω) (right (call (R := (probed In u N).Reply) (.peek (.inr g)))) (pk, (k, a), lg) =
          .pure (decide (fn (k g.1.1) (side (.inr (pk g.1.1, g.1.2))) = g.2), pk, (k, a), lg) :=
        (lawWith_call ..).trans (congrArg (fun b => PMF.pure (b, pk, (k, a), lg)) (decide_eq_decide.2 Iff.rfl))
      rw [e₂, mean_pure]
      exact (mean_pure ..).trans (h _ (X, l) (l, pk, (k, a), lg) ⟨rfl, rfl, i⟩)
  · rintro G ⟨X, l⟩ ⟨l', pk', ka, lg⟩ ⟨-, e, i⟩
    dsimp only at i e ⊢
    rw [e]
    rw [System.predicts, Math.fixed_anyOf _ _ (fun g => g.1 ∉ X ∧ Good side k pk g) _ fun g _ => ?_, mean_pure]
    · rfl
    · refine congrArg PMF.pure (propext (and_congr ?_ Option.some_inj))
      simp [Core.System.Fresh, System.Opened, i]
attribute [local irreducible] NoDraw Law.Calls in
theorem sim_eq (hν : 0 < ν) (n) (A : Foe In u N) (y : Seeds N) {pk : Fin N → PK} (hk : k = fun i => (y i).2) (hs : sd = fun i => (pk i).1) (inj : Injective sd)
    (hy : (fun i => (val (Math.join side (tab ω)) (allKeys y) i).1) = pk)
    (ok : ∀ e, Valid (st side k pk (val (Math.join side (tab ω)) (allRead pk)) e) (k e.1)) :
    mean (fixed (Math.join side (tab ω)) ((Cipher.Padded.simulate (P := params In u) ν (player n A y)).via (answers sd k a))) ind =
      mean (fixed (Math.join side (tab ω)) ((predictor ν A pk).serve (probed In u N).host (pk, (k, a), []) >>= fun r =>
        (probed In u N).predicts n r.1 r.2)) ind := by
  have l₀ (c) (_ : ¬ Sum.elim (fun _ => false) isSalt c) : lawWith (simHost' side ω sd k a ν) (lifts c) [] = .pure (Math.join side (tab ω) c, []) := by
    rcases c with c | z <;> refine (lawWith_call ..).trans ?_
    · rfl
    · simp only [simHost', Cipher.Padded.host]; rw [Cipher.Padded.answer]; rfl
  generalize hd : val (Math.join side (tab ω)) (allRead pk) = d at ok
  have a₁ : lawWith (simHost' side ω sd k a ν) (player n A y) [] = (unif (Own In N)).bind fun t => lawWith (simHost' side ω sd k a ν) (finder n k pk d t A) [] := by
    rw [player, lawWith_seq, law_lifts l₀ (quiet pk y).2.1 (quiet pk y).2.2, PMF.pure_bind, hy, lawWith_seq,
      law_lifts l₀ (quiet pk y).1.1 (quiet pk y).1.2, PMF.pure_bind, lawWith_sample_seq, hd, ← hk]
  have a₂ : lawWith (owner side ω) (predictor ν A pk) (pk, (k, a), []) = (unif (Own In N)).bind fun t =>
      lawWith (owner side ω) (Prod.fst <$> (watched pk t A).serve (back pk ν d) []) (pk, (k, a), []) := by
    rw [predictor, lawWith_seq, owner_left]; erw [fixed_eq_val _ (quiet pk y).1.1]; rw [PMF.pure_map, PMF.pure_bind, lawWith_sample_seq, hd]
  have a₃ := Moves.fixed_served (Math.join side (tab ω)) (Cipher.Padded.host (P := params In u) ν) (answers sd k a) (player n A y) []
  rw [Cipher.Padded.simulate, a₃, mean_map, a₁, mean_bind, fixed_bind, Late.fixed_serve, mean_bind, a₂, mean_bind]
  exact mean_congr _ fun t _ => (law_finder n k pk _ (fun _ _ => rfl) t A []).trans (back_eq side ω sd k a hν n pk _ hs inj ok _)
end Vrf.Symmetric.AsconVrf.Owners
