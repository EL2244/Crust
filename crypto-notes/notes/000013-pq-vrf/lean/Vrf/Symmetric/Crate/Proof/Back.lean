import Vrf.Symmetric.Crate.Proof.Desk
import Vrf.Vole.AesHide.Proof.Quantum.Padded
/-! # Against the simulator, the player is the predictor in its game -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {In : Type} {u : Setting} {α : Type} [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] {ν : ℕ}
  (side : Table (Ans expand In)) (ω : Ω (params In u)) (k : Key) (a : In → Padded.Pads (params In u))

def wrong : Padded.Call (params In u) (Hash In) → Bool | .inl (.inr s) => decide (¬ Valid s k) | _ => false
abbrev owner (c) (s : (probed In u).State) := fixed (Math.join side (tab ω)) ((probed In u).host c s)
abbrev answers := Padded.replies (wit (u := u) k) fun s => a s.x
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem owner_left (p : World (Ans expand In) (V (params In u)) α) (s) :
    lawWith (owner side ω) (left p) s = (fixed (Math.join side (tab ω)) p).map (·, s) := by
  induction p with
  | ret => exact (PMF.pure_map (·, s) _).symm
  | draw l f ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask c f ih => exact (PMF.pure_bind ..).trans (ih _)
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem owner_trials (pk l) (p : Padded.Sim (params In u) (Ans expand In) α) (h : Law.Calls (wrong k) p 0) :
    lawWith (owner side ω) (p.via trials) (pk, (k, a), l) = (fixed (Math.join side (tab ω)) (p.via (answers k a))).map (·, pk, (k, a), l) := by
  have one (c) (hc : wrong k c = false) : lawWith (owner side ω) (trials c) (pk, (k, a), l) =
      (fixed (Math.join side (tab ω)) (answers k a c)).map (·, pk, (k, a), l) := by
    rcases c with (c | s) | (g | g)
    · exact owner_left side ω (call c) _
    · have : Valid s k := by simpa [wrong] using hc
      simp only [answers, Padded.replies, wit, if_pos this]; exact (PMF.pure_map (·, pk, (k, a), l) true).symm
    · refine .trans ?_ (PMF.pure_map ..).symm
      refine (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) ?_)))
      by_cases v : Valid g.1 k <;> by_cases e : offset k = g.2 <;>
        simp [v, e, Padded.Trial.Passes, Padded.Trial.st, show witness g.1 k ∘ Sum.inl = g.2 ↔ offset k = g.2 by rw [head_witness]]
    · refine .trans ?_ (PMF.pure_map ..).symm
      refine (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) ?_)))
      by_cases v : Valid g.1 k <;> by_cases e : a g.1.x g.2.1 + g.2.2.1 (witness g.1 k) = g.2.2.2 <;>
        simp [v, e, Padded.Trial.Passes, Padded.Trial.st]
  induction p with
  | ret => exact (PMF.pure_map (·, pk, (k, a), l) _).symm
  | draw l f ih => exact ext_mean fun φ => (mean_bind ..).trans ((mean_congr _ fun b hb => by rw [ih b (h b hb), mean_map]).trans
      ((mean_map ..).trans (mean_bind ..)).symm)
  | ask c f ih =>
    refine (lawWith_bind ..).trans (.trans ?_ (congrArg _ (fixed_bind ..).symm))
    rw [one c (by have := h.1; simpa using this), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r (lawCalls_mono (h.2 r) (Nat.sub_le ..)))
omit [Fintype In] [Fintype (St In)] in
theorem right_calls (hν : 0 < ν) : (∀ z l, Law.Calls (wrong k) (Cipher.Padded.host (P := params In u) (RG := Ans expand In) ν (.hash z) l) 0) ∧
    ∀ s l, Valid s k → Law.Calls (wrong k) (Cipher.Padded.host (P := params In u) (RG := Ans expand In) ν (.prove s ()) l) 0 := by
  have rd (l z) : Reads Padded.onOracle (wrong k) (Padded.answer (P := params In u) (RG := Ans expand In) ν l z) 0 :=
    reads_mono (Padded.reads_answer (c := 0) (e := 0) (fun _ => le_rfl) (fun _ => le_rfl) l ν z (.inl hν)) (by have := price_eq 0 0 ν; omega)
  refine ⟨fun z l => lawCalls_map _ (reads_calls (rd l z)), fun s l v => ?_⟩
  unfold Cipher.Padded.host
  dsimp only
  split
  · trivial
  · refine lawCalls_bind (a := 0) (b := 0) (fun _ _ => trivial) fun σ => lawCalls_bind (a := 0) (b := 0) ?_ fun _ => trivial
    refine lawCalls_bind (a := 0) (b := 0) (Hop.calls_call _ (by simp [wrong, v])) fun r => ?_
    split; exacts [lawCalls_mono (Padded.calls_keep rd l s σ) (by simp), trivial]
abbrev simHost' (ν : ℕ) (c) (l : Shelf (params In u)) := fixed (Math.join side (tab ω)) ((Cipher.Padded.host ν c l).via (answers k a))
omit [Fintype (St In)] in
theorem back_eq (hν : 0 < ν) (n pk d) (ok : ∀ x, Valid (st side k pk d x) k) (p : Prog _ (Inner In u) (List (In × Block))) :
    mean (lawWith (fun c (τ : List In × Shelf (params In u)) => (lawWith (simHost' side ω k a ν) (desk k pk d c τ.1) τ.2).map
        fun r => (r.1.1, r.1.2, r.2)) p ([], [])) (fun r => ind (Wins n k pk side r.1 r.2.1)) =
      mean (lawWith (owner side ω) (Prod.fst <$> p.serve (back pk ν d) []) (pk, (k, a), [])) fun r =>
        mean (fixed (Math.join side (tab ω)) ((probed In u).predicts n r.1 r.2)) ind := by
  rw [lawWith_map, mean_map, lawWith_serve, mean_map]
  refine mean_rel (fun (τ : List In × Shelf (params In u)) (v : Shelf (params In u) × (probed In u).State) => τ.2 = v.1 ∧ v.2 = (pk, (k, a), v.2.2.2) ∧
    ∀ x, x ∈ τ.1 ↔ ∃ r, ⟨.output x, r⟩ ∈ v.2.2.2) ?_ p ⟨rfl, rfl, by simp⟩ ?_
  · rintro c ⟨X, l⟩ ⟨l', pk', ka, lg⟩ ⟨e₀, e, i⟩ φ φ' h
    obtain rfl : l = l' := e₀
    rw [e]; dsimp only at i ⊢; clear e
    simp only [mean_map]
    rcases c with (g | z) | (x | g)
    · simp only [desk, back, lawWith_map, lifts, lawWith_call, mean_map]
      erw [owner_left]
      exact (mean_pure ..).trans ((h _ _ (_, pk, (k, a), lg) ⟨rfl, rfl, i⟩).trans (Eq.symm ((mean_map ..).trans (mean_pure (side g) fun v => φ' (v, l, pk, (k, a), lg)))))
    · simp only [desk, back, lawWith_map, lifts, lawWith_call, mean_map, owner_trials side ω k a _ _ _ ((right_calls k hν).1 z l)]
      exact mean_congr _ fun r _ => h _ _ (_, pk, (k, a), lg) ⟨rfl, rfl, i⟩
    · have e₁ : simHost' side ω k a ν (.other (.inr (pk, x))) l = .pure (side (.inr (pk, x)), l) := rfl
      have e₂ : owner side ω (.inr (.output x)) (pk, (k, a), lg) = .pure (some (st side k pk d x).y, pk, (k, a), ⟨.output x, some (st side k pk d x).y⟩ :: lg) := rfl
      have e₃ (y s) : lawWith (owner side ω) (left (left ((frameOf In u).claim pk d x y))) s =
        .pure (⟨pk, x, y, d, side (.inr (pk, x)), ()⟩, s) := (owner_left ..).trans (PMF.pure_map ..)
      simp only [desk, back, pointOf, lawWith_call_seq, e₁, PMF.pure_bind, lawWith_map, lawWith_call, mean_map]
      erw [lawWith_seq, ask, lawWith_call, e₂, PMF.pure_bind, lawWith_seq, e₃, PMF.pure_bind, lawWith_map,
        owner_trials side ω k a _ _ _ ((right_calls k hν).2 _ l (ok x))]
      simp only [mean_map]
      exact mean_congr _ fun r _ => h _ _ (_, pk, (k, a), _) ⟨rfl, rfl, fun x' => by
        simp only [List.mem_cons, i, exists_or]
        exact or_congr_left ⟨fun e => ⟨_, by rw [e]⟩, fun ⟨_, e⟩ => by cases e; rfl⟩⟩
    · simp only [desk, back, pointOf, ask, lawWith_map, lawWith_call, mean_map]
      have e₂ : lawWith (owner side ω) (right (call (R := (probed In u).Reply) (.peek (.inr g)))) (pk, (k, a), lg) =
          .pure (decide (fn k (side (.inr (pk, g.1))) = g.2), pk, (k, a), lg) :=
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
theorem sim_eq (hν : 0 < ν) (n) (A : Foe In u) (s) {pk} (hy : val (Math.join side (tab ω)) (commits k s) = (pk, k))
    (ok : ∀ x, Valid (st side k pk (val (Math.join side (tab ω)) ((frameOf In u).read pk)) x) k) :
    mean (fixed (Math.join side (tab ω)) ((Cipher.Padded.simulate (P := params In u) ν (player n k A s)).via (answers k a))) ind =
      mean (fixed (Math.join side (tab ω)) ((predictor ν A pk).serve (probed In u).host (pk, (k, a), []) >>= fun r =>
        (probed In u).predicts n r.1 r.2)) ind := by
  have l₀ (c) (_ : ¬ Sum.elim (fun _ => false) isSalt c) : lawWith (simHost' side ω k a ν) (lifts c) [] = .pure (Math.join side (tab ω) c, []) := by
    rcases c with c | z <;> refine (lawWith_call ..).trans ?_
    · rfl
    · simp only [simHost', Cipher.Padded.host]; rw [Cipher.Padded.answer]; rfl
  generalize hd : val (Math.join side (tab ω)) ((frameOf In u).read pk) = d at ok
  have a₁ : lawWith (simHost' side ω k a ν) (player n k A s) [] = (unif (Own In)).bind fun t => lawWith (simHost' side ω k a ν) (finder n k pk d t A) [] := by
    rw [player, lawWith_seq, law_lifts l₀ (quiet k 0 s).2.1 (quiet k 0 s).2.2, PMF.pure_bind, hy, lawWith_seq,
      law_lifts l₀ (quiet k pk s).1.1 (quiet k pk s).1.2, PMF.pure_bind, lawWith_sample_seq, hd]
  have a₂ : lawWith (owner side ω) (predictor ν A pk) (pk, (k, a), []) = (unif (Own In)).bind fun t =>
      lawWith (owner side ω) (Prod.fst <$> (watched pk t A).serve (back pk ν d) []) (pk, (k, a), []) := by
    rw [predictor, lawWith_seq, owner_left, fixed_eq_val _ (quiet k pk s).1.1, PMF.pure_map, PMF.pure_bind, lawWith_sample_seq, hd]
  have a₃ := Moves.fixed_served (Math.join side (tab ω)) (Cipher.Padded.host (P := params In u) ν) (answers k a) (player n k A s) []
  rw [Cipher.Padded.simulate, a₃, mean_map, a₁, mean_bind, fixed_bind, Late.fixed_serve, mean_bind, a₂, mean_bind]
  exact mean_congr _ fun t _ => (law_finder n k pk _ (fun _ _ => rfl) t A []).trans (back_eq side ω k a hν n pk _ ok _)
end Vrf.Symmetric.AsconVrf
