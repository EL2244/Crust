import Vrf.Lattice.Proof.Secrecy.OutputsGames
import Vrf.Lattice.Proof.Streams.Main
/-! # The games of step 7 on fixed tables -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Out
open Classical Common Core Streams Claims Function Vrf.Math
open Quantum (Code)
variable {P : Params}

section
variable {Q G G' α σ τ : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {g : (x : G) → RG x} {g' : (x : G') → RG' x}
theorem fixed_abs {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G' RG' (R x × τ)} (abs : σ → τ) (I : σ → Prop)
    (step : ∀ x s, I s → fixed g' (h' x (abs s)) = (fixed g (h x s)).map (fun r => (r.1, abs r.2)) ∧
      ∀ r ∈ (fixed g (h x s)).support, I r.2) (p : Prog Q R α) (s : σ) (i : I s) :
    (fixed g (p.serve h s)).map Prod.fst = (fixed g' (p.serve h' (abs s))).map Prod.fst := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map Prod.fst (a, abs s)).symm
  | draw d k ih => exact (PMF.map_bind ..).trans ((congrArg d.bind (funext fun b => ih b s i)).trans (PMF.map_bind ..).symm)
  | ask x k ih =>
    change (fixed g (h x s >>= _)).map _ = (fixed g' (h' x (abs s) >>= _)).map _
    rw [fixed_seq, fixed_seq, (step x s i).1, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    exact bind_congr_support _ fun r hr => ih r.1 r.2 ((step x s i).2 r hr)
theorem fixed_untilBody {f : ℕ → Prog G RG (Verdict P)} {f' : ℕ → Prog G' RG' (Verdict P)} (e : ∀ a, fixed g (f a) = fixed g' (f' a))
    (l : List ℕ) : fixed g (untilBody f l) = fixed g' (untilBody f' l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [untilBody, fixed_seq, e]
    refine congrArg _ (funext fun v => ?_)
    split_ifs
    exacts [rfl, by rw [fixed_map, fixed_map, ih]]
theorem fixed_foldlM {β γ : Type} {f : β → γ → Prog G RG β} {f' : β → γ → Prog G' RG' β} (e : ∀ b c, fixed g (f b c) = fixed g' (f' b c))
    (l : List γ) (b : β) : fixed g (l.foldlM f b) = fixed g' (l.foldlM f' b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, fixed_seq, e, ih]
theorem fixed_simProve {H : Bytes → Prog G RG P.Stream} {H' : Bytes → Prog G' RG' P.Stream} {c : Input → Prog G RG (Option Bytes)}
    {c' : Input → Prog G' RG' (Option Bytes)} {k : Public P} {x : Input}
    (e : fixed g (H (hashIn P k.pk x 0 [])) = fixed g' (H' (hashIn P k.pk x 0 []))) (e' : fixed g (c x) = fixed g' (c' x)) (rnd s) :
    fixed g (simProve H c k x rnd s) = fixed g' (simProve H' c' k x rnd s) := by
  unfold simProve
  generalize List.range 4096 = l
  split
  · rfl
  simp only [fixed_seq, e, e']
  refine congrArg _ (funext fun σ => congrArg _ (funext fun c => ?_))
  cases c with
  | none => rfl
  | some c =>
    simp only [fixed_seq]
    rw [fixed_untilBody (g := g) (g' := g') fun _ => (fixed_sample ..).trans (fixed_sample ..).symm]
    refine congrArg _ (funext fun r => ?_)
    rw [fixed_foldlM (g := g) (g' := g') fun b v => ?_]
    · rfl
    · cases v <;> rfl
def look (s : Notes P) (p : Bytes) (v : P.Stream) : P.Stream := (s.1.find? (·.1 = p)).elim v (·.2)
theorem fixed_lookup {H : Bytes → Prog G RG P.Stream} {p v} (e : fixed g (H p) = .pure v) (s : Notes P) :
    fixed g (lookup H s p) = .pure (look s p v) := by
  unfold lookup look; cases s.1.find? (·.1 = p)
  exacts [e, rfl]
end

/-! ## The hash that is set to match -/
variable (g : (z : Input ⊕ Bytes ⊕ Input) → Tabs P z)
abbrev hashOf (p : Bytes) : P.Stream := g (.inr (.inl p))
def value (op : Input → Prop) (pk p : Bytes) : P.Stream := match named P pk p with
  | none => hashOf g p
  | some x => if op x ∧ p = point P pk x (g (.inl x)) then overBytes (hashOf g p) (g (.inr (.inr x))) else hashOf g p
theorem fixed_hash2 (op pk p) : fixed g (hash2 P op pk p) = .pure (value g op pk p) := by
  unfold hash2 value
  cases named P pk p with
  | none => rfl
  | some x =>
    by_cases o : op x
    · simp only [o, if_true, true_and]
      show fixed g (if _ then _ else _) = _
      split_ifs <;> rfl
    · simp only [o, if_false, false_and]; rfl
theorem named_none {pk p : Bytes} (h : ∀ x d, p ≠ hashIn P pk x 2 d) : named P pk p = none := dif_neg fun ⟨x, e⟩ => h x _ e
theorem named_point (pk : Bytes) (x : Input) (d : Bytes) : named P pk (hashIn P pk x 2 d) = some x := by
  have h : ∃ x', hashIn P pk x 2 d = hashIn P pk x' 2 ((hashIn P pk x 2 d).drop (hashIn P pk x' 2 []).length) :=
    ⟨x, by rw [drop_hashIn]⟩
  exact (dif_pos h).trans (congrArg some ((hashIn_inj rfl).1 h.choose_spec).2.1.symm)
theorem value_xof (op pk) {t : Fin 256} (h : t ≠ 3) (d) : value g op pk (xofIn P t d) = hashOf g (xofIn P t d) := by
  rw [value, named_none fun _ _ => xofIn_ne_hashIn h]
theorem value_zero (op pk x) : value g op pk (hashIn P pk x 0 []) = hashOf g (hashIn P pk x 0 []) := by
  rw [value, named_none fun _ _ e => by simpa using ((hashIn_inj rfl).1 e).2.2.1]
theorem output_value (h : P.Sized) (pk x) : output (value g (fun _ => True) pk (point P pk x (g (.inl x)))) = g (.inr (.inr x)) := by
  rw [value, point, named_point]
  simp only [point, and_self, if_true]
  exact ((Streams.Main.prefixes 0 0).2.2 P).1 h.stream _ _

/-! ## The code around the attacker, under the hosts of the two games -/
variable [NeZero P.q]
def joint (b : Bool) (c : Bytes ⊕ Ask) (u : (Public P × Notes P) × Set Input) :
    Prog _ (Tabs P) (Reply P c × (Public P × Notes P) × Set Input) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((core P).host c u.1).serve (answer P b) u.2
omit [NeZero P.q] in
theorem serve_plain {α : Type} (b) (p : Hashing P α) (s) : (p.via (plain P)).serve (answer P b) s = (·, s) <$> p.via (H P) := by
  rw [serve_via, ← serve_still]; simp only [plain, serve_call, answer]
omit [NeZero P.q] in
theorem fixed_H {α : Type} (p : Hashing P α) : fixed g (p.via (H P)) = fixed (hashOf g) p := fixed_via g _ _ (fun _ => rfl) p
theorem fixed_chance (D : Player P Prop) (b) :
    fixed g (do let r ← ((core P).run D ()).serve (answer P b) (← (games P).start); pure r.1) =
      (fixed (hashOf g) (uniformKey P)).bind fun k => (fixed g ((D fun _ => k.pk).serve (joint b) ((k, [], []), ∅))).map Prod.fst := by
  have e : (core P).run D () = (uniformKey P).via (plain P) >>= fun k => Prod.fst <$> (D fun _ => k.pk).serve (core P).host (k, [], []) :=
    bind_map_left ..
  simp only [e, pure_bind, serve_seq, serve_map, serve_plain, bind_map_left, fixed_seq, fixed_H, fixed_map, PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun k => ?_)
  erw [serve_serve_pair, fixed_map, PMF.bind_map]; rfl
theorem joint_hash (b p u) : fixed g (joint b (.inl p) u) =
    .pure (look u.1.2 p (value g (fun x => b ∨ x ∈ u.2) u.1.1.pk p), u) := by
  simp only [joint, core, lookup, look]
  cases u.1.2.1.find? (·.1 = p) with
  | some e => rfl
  | none => simp only [Option.elim, serve_map, serve_call, answer, fixed_map, fixed_hash2, PMF.pure_map]
theorem joint_prove (b i x rnd u) : fixed g (joint b (.inr (.act (.prove i x rnd))) u) =
    (fixed (hashOf g) (simProve call (fun _ => pure (claimOf P (lift P (g (.inl x))))) u.1.1 x rnd u.1.2)).map
      fun r => (r.1, (u.1.1, r.2), insert x u.2) := by
  simp only [joint, core, serve_seq, serve_call, serve_map, serve_plain, fixed_map, fixed_seq, fixed_H, answer, W, fixed_call, PMF.pure_map,
    PMF.pure_bind, PMF.map_comp]
  rfl
end Vrf.Lattice.Secrecy.Out
