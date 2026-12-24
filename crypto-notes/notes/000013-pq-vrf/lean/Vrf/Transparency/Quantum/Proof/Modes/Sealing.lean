import Vrf.Transparency.Quantum.Proof.Modes.Sim
/-! # Fresh keys at hashed points, on an ideal permutation -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Vrf.Qrom Fintype Function Seal
open Vrf.Symmetric.Ideal (counted_serve mean_fixed mean_fixed_sample mean_fixed_map tabled)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q Pl Z G K F : Type} {A : Q → Type} {V : Z → Type} {RG : G → Type} [AddCommGroup F] [Fintype F] [AddCommGroup K] [Fintype K]
  [Fintype Pl] (inn out : K →+ F) (pl : Pl → Z) (read : (z : Z) → V z → Fin 4 → F) (e : Q → Z ⊕ G) (m : (c : Q) → Two V RG (e c) → A c)
abbrev SReply (A : Q → Type) (Pl F : Type) : (Bool × F) ⊕ Q ⊕ Pl → Type := Two (fun _ => F) (Two A fun _ => Option (Fin 4 → F))
/-- Each place is a user. -/
def sealFront : (c : (Bool × F) ⊕ Q ⊕ Pl) → List Pl → Prog (Ask F K (Option Pl) Pl Z G) (Ask.Reply 4 V RG) (SReply A Pl F c × List Pl)
  | .inl x, l => .ask (.perm x) fun y => .ret (y, l)
  | .inr (.inl c), l => .ask (.side (e c)) fun y => .ret (m c y, l)
  | .inr (.inr z), l => if z ∈ l then .ret (none, l) else .ask (.seal (some z) z) fun y => .ret (some y, z :: l)
variable (D : Prog _ (SReply A Pl F) Prop)
def sealLow : Prog (Ask F K (Option Pl) Pl Z G) (Ask.Reply 4 V RG) Prop := Prod.fst <$> D.serve (sealFront e m) []
/-- The host of the game on tables, where `f` is the law of the values at a new place. -/
def sealHost (t : Table (Two V RG)) (P : Equiv.Perm F) (f : Pl → PMF (Fin 4 → F)) : (c : (Bool × F) ⊕ Q ⊕ Pl) → List Pl →
    Prog Empty (fun _ => Unit) (SReply A Pl F c × List Pl)
  | .inl x, l => pure (both P x, l)
  | .inr (.inl c), l => pure (m c (t (e c)), l)
  | .inr (.inr z), l => if z ∈ l then pure (none, l) else (fun v => (some v, z :: l)) <$> sample (f z)
abbrev noTable : Table fun _ : Empty => Unit := fun _ => ()
theorem mean_new {Q α β : Type} {A : Q → Type} (t : Table A) (f : PMF α) (g : α → β) (ψ : β → ℝ≥0∞) :
    mean (fixed t (g <$> sample f)) ψ = mean f fun v => ψ (g v) := (mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..)
theorem seal_low (t P ok) (f : Pl → PMF (Fin 4 → F)) (hf : ∀ z φ, mean (f z) φ = mean (fixed t (ok.elim coin fun k : Option Pl → K =>
      pure fun i => P (read _ (t (.inl (pl z))) i + inn (k (some z))) + out (k (some z)))) φ) :
    mean (fixed t (Prod.fst <$> (sealLow e m D).serve (below inn out none pl read P ok) [])) ind =
      mean (fixed noTable (D.serve (sealHost e m t P f) [])) fun r => ind r.1 := by
  simp only [sealLow, Common.serve_map, serve_serve_pair, mean_fixed_map]
  refine Steps.run (Rel := fun u l => u.1 = l ∧ ∀ x ∈ u.2, x.2.1 ∈ l) (fun c u l r ψ ψ' hψ => ?_) D ind ⟨rfl, nofun⟩
  obtain ⟨l, s⟩ := u
  obtain ⟨rfl, r⟩ := r
  rcases c with c | c | z
  iterate 2 exact (mean_pure _ _).trans ((hψ _ _ _ ⟨rfl, r⟩).trans (mean_pure _ _).symm)
  simp only [sealFront, sealHost]
  split <;> rename_i h
  · exact (mean_pure _ _).trans ((hψ _ _ _ ⟨rfl, r⟩).trans (mean_pure _ _).symm)
  · have n : s.find? (·.2.1 = z) = none := List.find?_eq_none.2 fun x hx u => h (of_decide_eq_true u ▸ r x hx)
    simp only [Prog.serve, below, owner, n]
    refine .trans ?_ ((hf z _).symm.trans (mean_new ..).symm)
    have (y : Fin 4 → F) := hψ (some y) (z :: l, s ++ [(some z, z, read _ (t (.inl (pl z))), y)]) (z :: l) ⟨rfl, fun x hx =>
      (List.mem_append.1 hx).elim (fun u => List.mem_cons_of_mem _ (r x u)) fun u => by rw [List.mem_singleton.1 u]; exact List.mem_cons_self⟩
    cases ok
    · exact (mean_bind ..).trans (.trans (mean_congr _ fun y _ => (mean_pure _ _).trans ((this y).trans
        (mean_pure y fun v => ψ' (some v, z :: l)).symm)) (mean_bind ..).symm)
    · exact (mean_pure _ _).trans ((this _).trans (mean_pure _ fun v => ψ' (some v, z :: l)).symm)
/-- A key for each place, drawn at its first use or at the start. -/
theorem seal_keys (t : Table (Two V RG)) (P) (v : K → Pl → Fin 4 → F) (l : List Pl) :
    mean (fixed noTable (D.serve (sealHost e m t P fun z => (unif K).map (v · z)) l)) (fun r => ind r.1) =
      mean (unif (Option Pl → K)) fun k => mean (fixed noTable (D.serve (sealHost e m t P fun z => .pure (v (k (some z)) z)) l)) fun r => ind r.1 := by
  induction D generalizing l with
  | ret a => exact (mean_pure _ _).trans ((mean_const _ _).symm.trans (mean_congr _ fun _ _ => (mean_pure (a, l) fun r => ind r.1).symm))
  | draw d f ih =>
    refine (mean_bind _ _ _).trans ((mean_congr _ fun b _ => ih b l).trans ((mean_comm ..).trans (mean_congr _ fun _ _ => ?_)))
    exact (mean_bind _ _ _).symm
  | ask c f ih =>
    rcases c with c | c | z
    iterate 2 exact ih _ l
    simp only [Prog.serve, sealHost]
    split <;> rename_i h
    · exact ih _ l
    refine (mean_bind ..).trans (.trans ?_ (mean_congr _ fun k _ => ((mean_bind ..).trans (mean_pure ..)).symm))
    rw [mean_map, Modes.unif_update (some z), mean_comm]
    refine mean_congr _ fun κ _ => (ih _ (z :: l)).trans (mean_congr _ fun k _ => ?_)
    simp only [update_self]
    refine Steps.run (Rel := fun u u' => u = u' ∧ z ∈ u) (fun c u u' r ψ ψ' hψ => ?_) _ ind ⟨rfl, List.mem_cons_self⟩
    obtain ⟨rfl, r⟩ := r
    rcases c with c | c | x
    iterate 2 exact (mean_pure _ _).trans ((hψ _ _ _ ⟨rfl, r⟩).trans (mean_pure _ _).symm)
    simp only [sealHost]
    split <;> rename_i h'
    · exact (mean_pure _ _).trans ((hψ _ _ _ ⟨rfl, r⟩).trans (mean_pure _ _).symm)
    · rw [update_of_ne fun (u : some x = some z) => h' (Option.some.inj u ▸ r)]
      exact (mean_bind ..).trans ((mean_congr _ fun y _ => (mean_pure _ _).trans ((hψ _ _ _ ⟨rfl, List.mem_cons_of_mem _ r⟩).trans
        (mean_pure _ _).symm)).trans (mean_bind ..).symm)
theorem seal_high (t : Table (Two V RG)) (P) (g : Pl → Prog Q A (Fin 4 → F)) (f : Pl → PMF (Fin 4 → F))
    (hf : ∀ z φ, mean (fixed (fun c => m c (t (e c))) (g z)) φ = mean (f z) φ)
    (h : (c : Q ⊕ Pl) → List Pl → Prog Q A (Two A (fun _ => Option (Fin 4 → F)) c × List Pl)) (h₁ : ∀ c l, h (.inl c) l = (·, l) <$> call c)
    (h₂ : ∀ z l, h (.inr z) l = if z ∈ l then pure (none, l) else (fun v => (some v, z :: l)) <$> g z) :
    mean (fixed (fun c => m c (t (e c))) (Prod.fst <$> (Ideal.fixing P D).serve h [])) ind =
      mean (fixed noTable (D.serve (sealHost e m t P f) [])) fun r => ind r.1 := by
  rw [mean_fixed_map, Ideal.fixing, serve_via]
  refine Steps.run (Rel := Eq) (fun c u l r ψ ψ' hψ => ?_) D ind rfl
  subst r
  obtain rfl : ψ = ψ' := funext fun r => hψ r.1 r.2 r.2 rfl
  rcases c with c | c | z
  · exact (mean_pure _ _).trans (mean_pure _ _).symm
  · simp only [serve_call, h₁]; exact (mean_pure _ _).trans (mean_pure _ _).symm
  · simp only [serve_call, h₂, sealHost]
    split
    · exact (mean_pure _ _).trans (mean_pure _ _).symm
    · exact (mean_fixed_map ..).trans ((hf ..).trans ((mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..)).symm)
theorem seal_counted {o : (Bool × F) ⊕ Q ⊕ Pl → Bool} {o' : Ask F K (Option Pl) Pl Z G → Bool} {q d h}
    (hD : Counted (Sum.elim all Sum.isLeft) o 1 q d h D) (h₁ : ∀ x, (o' (.perm x)).toNat ≤ (o (.inl x)).toNat)
    (h₂ : ∀ x, (o' (.side (e x))).toNat ≤ (o (.inr (.inl x))).toNat) (h₃ : ∀ x, (o' (.seal (some x) x)).toNat ≤ (o (.inr (.inr x))).toNat) :
    Counted Ask.mark o' 1 q d h (sealLow (K := K) e m D) := by
  have := counted_serve (host := fun _ : Unit => sealFront (K := K) e m) hD (a' := Ask.mark) (o' := o') (fun _ x b hx => ?_)
    (fun _ x b => ?_) (n := 0) (pre := pure ()) trivial fun _ => []
  · simpa only [sealLow, pure_bind, Functor.map_map, Nat.zero_add] using this.map (·.1.1)
  · rcases x with x | x | x
    · exact ⟨.ask (.perm _) .ret, ⟨rfl, h₁ .., fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.side (e x)) fun y => .ret (m x y), ⟨rfl, h₂ .., fun _ => trivial⟩, rfl⟩
    · cases hx
  · rcases x with x | x | x
    exacts [⟨h₁ .., fun _ => trivial⟩, ⟨h₂ .., fun _ => trivial⟩, by
      simp only [sealFront]; split; exacts [trivial, ⟨h₃ .., fun _ => trivial⟩]]
theorem seal_calls {n} (hD : Law.Calls (Sum.elim (fun _ => false) Sum.isRight) D n) : Law.Calls Ask.req (sealLow (K := K) e m D) n := by
  refine Law.calls_map.2 (Modes.calls_serve (fun x b => ?_) hD _)
  rcases x with x | x | x
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, by
    simp only [sealFront]; split; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]]
theorem sealing_le [∀ z, Fintype (V z)] {W : Env Q A} {ν : (z : Z) → PMF (V z)} {E : Env G RG} {o : Z → Bool} (hE : Whole E)
    (via : Symmetric.Via W (beside (.random ν) E) fun c => m c <$> call (e c)) (hp : Injective pl)
    (ho : ∀ x, o (pl x) ∧ (ν _).map (read (pl x)) = unif _) {pt : Pl → Prog Q A (Fin 4 → F)}
    (hpt : ∀ (t : Table (Two V RG)) z, fixed (fun c => m c (t (e c))) (pt z) = .pure (read _ (t (.inl (pl z))))) {u : Q ⊕ Pl → Bool}
    (hu : ∀ x, (Ask.onH (F := F) (K := K) (Us := Option Pl) (Pl := Pl) o (.side (e x))).toNat ≤ (u (.inl x) || false).toNat) {q d h q' d' h' n}
    (b : Budget Sum.isLeft (fun _ => false) u Sum.isRight D q d h q' d' h' n) (μ : ℕ) :
    |Ideal.ideally fun P => sealing W pt (fun k => Ideal.keyed inn out P k) (Ideal.fixing P D)| ≤
      keyedBound 4 μ n (Nat.card inn.range) (Nat.card out.range) (card F) (work q (max d (n + 1 : ℕ)) h) (work q' d' (h' + 1 : ℕ)) := by
  simp only [Ideal.ideally, sealing, sub_div, Finset.sum_sub_distrib, ← pr_sample]
  have tab := tabled (ν := ν) hE
  have fx (t) (p : Prog Q A Prop) : fixed t (p.via fun c => m c <$> call (R := Two V RG) (e c)) = fixed (fun c => m c (t (e c))) p :=
    Proof.fixed_via t (h := fun c => m c <$> call (R := Two V RG) (e c)) (fun _ _ => trivial) p
  rw [via.pr, via.pr, Proof.pr_eq tab (p' := sample (unif F) >>= fun w => Seal.real inn out none 0 w pl read (sealLow e m D)) fun t => ?_,
    Proof.pr_eq tab (p := Prog.via _ _) (p' := sample (unif F) >>= fun _ => Prod.fst <$> Seal.idle inn out none pl read (sealLow e m D)) fun t => ?_]
  · exact avg_le _ _ _ fun w => Seal.gap inn out none 0 w pl read hp ho hE
      (seal_counted e m D b.perm (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl)
      (seal_counted e m D b.hash (fun _ => le_rfl) hu fun _ => by simp [Ask.onH]) (seal_calls e m D b.ask) μ
  · rw [fx]
    simp only [← mean_ind_true, mean_fixed_sample, mean_const, Seal.idle, _root_.map_bind]
    refine mean_congr _ fun P _ => (seal_high e m D t P _ (fun _ => unif _) (fun z φ => ?_) _ (fun _ _ => rfl) fun _ _ => rfl).trans
      (seal_low inn out pl read e m D t P none _ fun z φ => ?_).symm
    · exact (mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..)
    · exact ((mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..)).symm
  · rw [fx]
    simp only [← mean_ind_true, mean_fixed_sample, Seal.real]
    let v (P : Equiv.Perm F) (k : K) (z : Pl) (i : Fin 4) := P (read _ (t (.inl (pl z))) i + inn k) + out k
    let ψ (k : Option Pl → K) (P : Equiv.Perm F) := mean (fixed t (Prod.fst <$> (sealLow e m D).serve (below inn out none pl read P (some k)) [])) ind
    refine .trans (b := mean (unif _) fun P => mean (unif _) fun k => ψ k P) (mean_congr _ fun P _ => ?_) ?_
    · refine (seal_high e m D t P _ (fun z => (unif K).map (v P · z)) (fun z φ => ?_) _ (fun _ _ => rfl) fun _ _ => rfl).trans
        ((seal_keys e m D t P (v P) []).trans (mean_congr _ fun k _ => (seal_low inn out pl read e m D t P (some k) _ fun z φ => ?_).symm))
      · rw [mean_fixed, hpt, mean_pure, mean_map]
        exact (mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..)
      · rfl
    · rw [mean_comm, mean_comm (unif F)]
      exact .trans (congrArg (mean · _) (by congr; exact Subsingleton.elim _ _)) <| mean_congr _ fun k _ => (mean_fit (fun P => Equiv.subLeft (P (0 + inn (k none)) + out (k none)))
        (fun P => P (0 + inn (k none)) + out (k none)) (fun P c => by simp only [shift, Equiv.trans_apply, Equiv.subRight_apply, Equiv.subLeft_apply]; abel) fun _ => ψ k).symm
end Vrf.Transparency.Post
