import Vrf.Transparency.Quantum.Proof.Modes.Sim
/-! # One generation on an ideal permutation -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Vrf.Qrom Fintype Function Seal
open Vrf.Symmetric.Ideal (counted_serve mean_fixed mean_fixed_sample mean_fixed_map tabled)
open Vrf.Symmetric (Via)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {G X U K S F Pub Z : Type} {R : G → Type} {V : Z → Type} [AddCommGroup F] [Fintype F] [AddCommGroup K] [Fintype K]
  [Fintype S] [Nonempty S] [Fintype U]

/-- What the bound needs of a labelling over a permutation, at a table `g` of the hashes of keys. The labels are calls of `τ P`. -/
structure Shaped (L : Equiv.Perm F → Labelling R U F K Pub) (j : ℕ) (νX : X → PMF U) (A B : K →+ F) (S : Type) [Fintype S] [Nonempty S]
    (g : Table R) where
  (τ : Equiv.Perm (Equiv.Perm F)) (flip : Bool × F → Bool × F) (pub : S → F → Pub) (ρ : S → F → U → F) (v w : S → F → F)
  (fit : K → S → Equiv.Perm F → F) (y : K → S → Equiv.Perm F → F ≃ F)
  turns : ∀ P x, both P x = both (τ P) (flip x)
  key : ∀ P φ, mean (fixed g ((L P).keygen j)) φ = mean (unif (K × S)) fun a => φ (a.1, pub a.2 (fit a.1 a.2 (τ P)))
  fake : ∀ P φ, mean (fixed g ((L P).fake j)) φ = mean (unif (S × F)) fun a => φ (pub a.1 a.2)
  label : ∀ P k s c u, (L P).label k (pub s c) u = τ P (ρ s c u + A k) + B k
  next : ∀ P p l, (L P).next p l = unif F
  even : ∀ s c x, (νX x).map (ρ s c) = unif F
  shifts : ∀ k s Q c, y k s Q c = Q (v s c + A k) + B k - w s c
  fits : ∀ k s Q c, fit k s (shift Q (y k s Q c)) = c
abbrev DCall (G X Z F K : Type) := (Bool × F) ⊕ Tell ((G ⊕ X) ⊕ Z) X ⊕ K
abbrev DReply (R : G → Type) (X U F K Pub : Type) (V : Z → Type) : DCall G X Z F K → Type :=
  Two (fun _ => F) (Two (Tell.Reply (Hashes R X U V) F Pub) fun _ => Bool)
abbrev Low (X U F K : Type) := Prog (Ask F K Unit X X Empty) (Ask.Reply 1 (fun _ => U) fun _ => Unit)
/-- The front of the game of keyed calls. Its state says whether the key was made. -/
def wrap (g : Table (Two R V)) (flip : Bool × F → Bool × F) (p : Pub) : (c : DCall G X Z F K) → Bool → Low X U F K (DReply R X U F K Pub V c × Bool)
  | .inl x, b => .ask (.perm (flip x)) fun y => .ret (y, b)
  | .inr (.inl (.pass (.inl (.inl y)))), b => .ret (g (.inl y), b)
  | .inr (.inl (.pass (.inl (.inr x)))), b => .ask (.side (.inl x)) fun y => .ret (y, b)
  | .inr (.inl (.pass (.inr z))), b => .ret (g (.inr z), b)
  | .inr (.inl .pub), _ => .ret (p, true)
  | .inr (.inl (.label x)), _ => .ask (.seal () x) fun y => .ret (y 0, true)
  | .inr (.inr k), true => .ask (.test k) fun y => .ret (y, true)
  | .inr (.inr _), false => .ret (false, false)
def whole (g : Table (Two R V)) (t : Table (Two (fun _ : X => U) fun _ : Empty => Unit)) : Table (Hashes R X U V)
  | .inl (.inl y) => g (.inl y) | .inl (.inr x) => t (.inl x) | .inr z => g (.inr z)
theorem fixed_left (g t) {α : Type} (p : Prog G R α) : fixed (whole (V := V) (X := X) (U := U) g t) (left (left p)) = fixed (fun y => g (.inl y)) p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => exact ih _
variable {L : Equiv.Perm F → Labelling R U F K Pub} {j : ℕ} {νX : X → PMF U} {A B : K →+ F} {g : Table (Two R V)}
  (M : Shaped L j νX A B S fun y => g (.inl y)) (D : Prog _ (DReply R X U F K Pub V) Prop)
abbrev Shaped.read (s : S) (c : F) (_ : X) (u : U) (_ : Fin 1) : F := M.ρ s c u
def Shaped.low (s : S) (c : F) : Low X U F K Prop := Prod.fst <$> D.serve (wrap g M.flip (M.pub s c)) false
theorem both_hosts {σ α : Type} (P) (h : (c : _) → σ → _) (s) (T) (φ : α → ℝ≥0∞) (D : Prog _ (DReply R X U F K Pub V) α) :
    mean (fixed T (Prod.fst <$> (Ideal.fixing P D).serve (R' := Hashes R X U V) h s)) φ = mean (fixed T (D.serve
      (fun | .inl z, s => pure (both P z, s) | .inr c, s => h c s) s)) fun r => φ r.1 := by
  rw [mean_fixed_map, Ideal.fixing, serve_via]
  congr 3; funext c s; cases c
  · rfl
  · exact serve_call ..
theorem low_host (s c) (h : (c : _) → List (Entry F Unit X 1) → _) (t) (φ : Prop → ℝ≥0∞) :
    mean (fixed t (Prod.fst <$> (M.low D s c).serve (R' := Two (fun _ : X => U) fun _ : Empty => Unit) h [])) φ =
      mean (fixed t (D.serve (fun x (u : Bool × _) => (fun r => (r.1.1, r.1.2, r.2)) <$> (wrap g M.flip (M.pub s c) x u.1).serve h u.2)
        (false, []))) fun r => φ r.1 := by
  simp only [Shaped.low, Common.serve_map, serve_serve_pair, mean_fixed_map]
theorem real_fixed (t) : mean (unif _) (fun P => mean (fixed (whole g t) (Prod.fst <$> (Ideal.fixing P D).serve (realGen (L P) j) none)) ind) =
    mean (unif (S × F)) fun a => mean (fixed t (Seal.real A B () (M.v a.1 a.2) (M.w a.1 a.2) id (M.read a.1 a.2) (M.low D a.1 a.2))) ind := by
  let ψ (k : K) (s : S) (c : F) (Q : Equiv.Perm F) := mean (fixed t (Prod.fst <$> (M.low D s c).serve
    (below A B () id (M.read s c) Q (some fun _ => k)) [])) ind
  have one (P) : mean (fixed (whole g t) (Prod.fst <$> (Ideal.fixing P D).serve (realGen (L P) j) none)) ind =
      mean (unif (K × S)) fun a => ψ a.1 a.2 (M.fit a.1 a.2 (M.τ P)) (M.τ P) := by
    simp only [ψ, both_hosts, low_host]
    let Rel (a : K × S) (u : Option (K × Pub)) (u' : Bool × List (Entry F Unit X 1)) : Prop := let c := M.fit a.1 a.2 (M.τ P)
      u = some (a.1, M.pub a.2 c) ∧ u'.1 = true ∧ ∀ e ∈ u'.2, e.2.2.2 0 = M.τ P (M.ρ a.2 c (t (.inl e.2.1)) + A a.1) + B a.1
    have lab (a : K × S) (x b l) (hl : (Rel a (some (a.1, M.pub a.2 (M.fit a.1 a.2 (M.τ P)))) (true, l))) (ψ' : _ → ℝ≥0∞) (v)
        (hv : ∀ u', Rel a (some (a.1, M.pub a.2 (M.fit a.1 a.2 (M.τ P)))) u' → v = ψ' (M.τ P (M.ρ a.2 (M.fit a.1 a.2 (M.τ P)) (t (.inl x)) + A a.1) + B a.1, u')) :
        v = mean (fixed t ((fun r => (r.1.1, r.1.2, r.2)) <$> (wrap g M.flip (M.pub a.2 (M.fit a.1 a.2 (M.τ P))) (.inr (.inl (.label x))) b).serve
          (below A B () id (M.read a.2 (M.fit a.1 a.2 (M.τ P))) (M.τ P) (some fun _ => a.1)) l)) ψ' := by
      simp only [wrap, Prog.serve, below, owner]
      split
      · rename_i e he
        obtain rfl : e.2.1 = x := by simpa using List.find?_some he
        refine (hv (true, l) hl).trans (.symm ((mean_pure _ _).trans ?_))
        rw [← hl.2.2 e (List.mem_of_find?_eq_some he)]
      · refine (hv (true, l ++ [((), x, _, _)]) ⟨rfl, rfl, fun e he => (List.mem_append.1 he).elim (hl.2.2 e) fun h => ?_⟩).trans (mean_pure _ _).symm
        rw [List.mem_singleton.1 h]; rfl
    refine eager (Rel := Rel) (fun a c u u' e ψ ψ' hψ => ?_) _ (fun c => ?_) D ind
    · obtain ⟨b, l⟩ := u'
      obtain ⟨rfl, rfl, e⟩ := e
      have r : Rel a _ (true, l) := ⟨rfl, rfl, e⟩
      rcases c with c | (((c | c) | c) | _ | x) | c
      · exact (mean_pure _ _).trans ((by rw [← M.turns]; exact hψ _ _ _ r : _ = ψ' (both (M.τ P) (M.flip c), _)).trans (mean_pure _ _).symm)
      iterate 4 exact (mean_pure _ _).trans ((hψ _ _ _ r).trans (mean_pure _ _).symm)
      · exact (mean_pure _ _).trans (lab a x _ l r _ _ fun u' e => by rw [← M.label]; exact hψ _ _ _ e)
      · exact (mean_pure _ _).trans ((hψ _ _ _ r).trans (mean_pure _ _).symm)
    · rcases c with c | (((c | c) | c) | _ | x) | c
      · exact .inl ⟨_, rfl, fun a => M.turns P c ▸ rfl⟩
      iterate 3 exact .inl ⟨_, rfl, fun a => rfl⟩
      · refine .inr fun ψ ψ' hψ => ?_
        refine (mean_fixed_map ..).trans ((congrArg (mean · _) (fixed_left ..)).trans ((M.key ..).trans (mean_congr _ fun a _ => ?_)))
        exact (hψ a _ _ (true, []) ⟨rfl, rfl, nofun⟩).trans (mean_pure _ _).symm
      · refine .inr fun ψ ψ' hψ => ?_
        refine (mean_fixed ..).trans ((congrArg (mean · _) (fixed_left ..)).trans ((M.key ..).trans (mean_congr _ fun a _ => ?_)))
        exact (mean_pure _ _).trans (lab a x _ [] ⟨rfl, rfl, nofun⟩ _ _ fun u' e => by rw [← M.label]; exact hψ _ _ _ _ e)
      · exact .inl ⟨false, rfl, fun a => rfl⟩
  simp only [one, Seal.real, mean_fixed_sample, mean_unif_prod]
  rw [mean_unif_equiv M.τ fun Q => mean (unif K) fun k => mean (unif S) fun s => ψ k s (M.fit k s Q) Q, mean_comm]
  conv_lhs => enter [2, k]; rw [mean_comm]
  rw [mean_comm]
  refine mean_congr _ fun s _ => ?_
  rw [mean_comm (unif F)]
  refine .trans (mean_congr _ fun k _ => ?_) (@mean_unif_congr _ _ _ _ (_) (_) (Equiv.funUnique Unit K).symm _)
  rw [← mean_fit (M.y _ s) (M.fit _ s) (M.fits _ s) (ψ _ s)]
  simp only [M.shifts]; rfl
theorem idle_fixed (t) : mean (unif _) (fun P => mean (fixed (whole g t) (Prod.fst <$> (Ideal.fixing P D).serve (idealGen (L P) j) (none, []))) ind) =
    mean (unif (S × F)) fun a => mean (fixed t (Prod.fst <$> Seal.idle A B () id (M.read a.1 a.2) (M.low D a.1 a.2))) ind := by
  have one (P) : mean (fixed (whole g t) (Prod.fst <$> (Ideal.fixing P D).serve (idealGen (L P) j) (none, []))) ind =
      mean (unif (S × F)) fun a => mean (fixed t (Prod.fst <$> (M.low D a.1 a.2).serve (below A B () id (M.read a.1 a.2) (M.τ P) none) [])) ind := by
    simp only [both_hosts, low_host]
    let Rel (a : S × F) (u : Option Pub × List (X × F)) (u' : Bool × List (Entry F Unit X 1)) : Prop :=
      u = (some (M.pub a.1 a.2), u'.2.map fun e => (e.2.1, e.2.2.2 0)).map id List.reverse ∧ u'.1 = true ∧ (u'.2.map (·.2.1)).Nodup
    have lab (a : S × F) (x b) (l : List (Entry F Unit X 1)) (nd : (l.map (·.2.1)).Nodup) (ψ : _ → ℝ≥0∞) (ψ' : _ → ℝ≥0∞)
        (hψ : ∀ r u u', Rel a u u' → ψ (r, u) = ψ' (r, u')) :
        mean (fixed (whole g t) ((fun r => (r.1, some (M.pub a.1 a.2), r.2)) <$> (L P).draw (M.pub a.1 a.2) x
          (l.map fun e => (e.2.1, e.2.2.2 0)).reverse)) ψ =
        mean (fixed t ((fun r => (r.1.1, r.1.2, r.2)) <$> (wrap g M.flip (M.pub a.1 a.2) (.inr (.inl (.label x))) b).serve
          (below A B () id (M.read a.1 a.2) (M.τ P) none) l)) ψ' := by
      simp only [wrap, Prog.serve, below, owner, Labelling.draw]
      split <;> rename_i h₁ <;> split <;> rename_i h₂
      · rename_i r _ e
        have a₁ := List.mem_of_find?_eq_some h₁; have a₂ := List.find?_some h₁
        have b₁ := List.mem_of_find?_eq_some h₂; have b₂ := List.find?_some h₂
        simp only [List.mem_reverse, List.mem_map, decide_eq_true_eq] at a₁ a₂ b₂
        obtain ⟨e', m, rfl⟩ := a₁
        obtain rfl : e' = e := List.inj_on_of_nodup_map nd m b₁ (a₂.trans b₂.symm)
        exact (mean_pure _ _).trans ((hψ _ _ (true, l) ⟨rfl, rfl, nd⟩).trans (mean_pure _ _).symm)
      · have a₁ := List.mem_of_find?_eq_some h₁; have a₂ := List.find?_some h₁
        simp only [List.mem_reverse, List.mem_map, decide_eq_true_eq] at a₁ a₂
        obtain ⟨e', m, rfl⟩ := a₁
        exact absurd (decide_eq_true a₂) (List.find?_eq_none.1 h₂ e' m)
      · have b₁ := List.mem_of_find?_eq_some h₂; have b₂ := List.find?_some h₂
        exact absurd b₂ (List.find?_eq_none.1 h₁ _ (List.mem_reverse.2 (List.mem_map_of_mem b₁)))
      · rw [M.next]
        refine (mean_bind ..).trans (.trans ?_ (mean_bind ..).symm)
        rw [← mean_unif_congr (Equiv.funUnique (Fin 1) F)]
        refine mean_congr _ fun y _ => (mean_pure _ _).trans ((hψ _ _ (true, l ++ [((), x, _, y)]) ⟨by simp, rfl, ?_⟩).trans (mean_pure _ _).symm)
        simp at h₂; simpa [List.nodup_append, nd] using fun a x b c h => h₂ x a b c h
    refine eager (Rel := Rel) (fun a c u u' e ψ ψ' hψ => ?_) _ (fun c => ?_) D ind
    · obtain ⟨b, l⟩ := u'
      obtain ⟨rfl, rfl, e⟩ := e
      have r : Rel a _ (true, l) := ⟨rfl, rfl, e⟩
      rcases c with c | (((c | c) | c) | _ | x) | c
      · exact (mean_pure _ _).trans ((by rw [← M.turns]; exact hψ _ _ _ r : _ = ψ' (both (M.τ P) (M.flip c), _)).trans (mean_pure _ _).symm)
      iterate 4 exact (mean_pure _ _).trans ((hψ _ _ _ r).trans (mean_pure _ _).symm)
      · exact lab a x _ l e _ _ hψ
      · exact (mean_pure _ _).trans ((hψ _ _ _ r).trans (mean_pure _ _).symm)
    · rcases c with c | (((c | c) | c) | _ | x) | c
      · exact .inl ⟨_, rfl, fun a => M.turns P c ▸ rfl⟩
      iterate 3 exact .inl ⟨_, rfl, fun a => rfl⟩
      · refine .inr fun ψ ψ' hψ => ?_
        refine (mean_fixed_map ..).trans ((congrArg (mean · _) (fixed_left ..)).trans ((M.fake ..).trans (mean_congr _ fun a _ => ?_)))
        exact (hψ a _ _ (true, []) ⟨rfl, rfl, List.nodup_nil⟩).trans (mean_pure _ _).symm
      · refine .inr fun ψ ψ' hψ => ?_
        refine (mean_fixed ..).trans ((congrArg (mean · _) (fixed_left ..)).trans ((M.fake ..).trans (mean_congr _ fun a _ => ?_)))
        exact lab a x _ [] List.nodup_nil _ _ (hψ a)
      · exact .inl ⟨false, rfl, fun a => rfl⟩
  simp only [one, Seal.idle, _root_.map_bind, mean_fixed_sample]
  rw [mean_comm]
  exact mean_congr _ fun a _ => mean_unif_equiv M.τ fun Q => mean (fixed t (Prod.fst <$> (M.low D a.1 a.2).serve
    (below A B () id (M.read a.1 a.2) Q none) [])) ind
theorem low_counted {o : DCall G X Z F K → Bool} {o' : Ask F K Unit X X Empty → Bool} {q d h} (s c)
    (hD : Counted (Sum.elim all Prober.oracle) o 1 q d h D) (h₁ : ∀ x y, (o' (.perm x)).toNat ≤ (o (.inl y)).toNat)
    (h₂ : ∀ x, (o' (.side (.inl x))).toNat ≤ (o (.inr (.inl (.pass (.inl (.inr x)))))).toNat)
    (h₃ : ∀ x, (o' (.seal () x)).toNat ≤ (o (.inr (.inl (.label x)))).toNat)
    (h₄ : ∀ k, (o' (.test k)).toNat ≤ (o (.inr (.inr k))).toNat) : Counted Ask.mark o' 1 q d h (M.low D s c) := by
  have := counted_serve (host := fun _ : Unit => wrap g M.flip (M.pub s c)) hD (a' := Ask.mark) (o' := o') (fun _ x b hx => ?_)
    (fun _ x b => ?_) (n := 0) (pre := pure ()) trivial fun _ => false
  · simpa only [Shaped.low, pure_bind, Functor.map_map, Nat.zero_add] using this.map (·.1.1)
  · rcases x with x | (((x | x) | x) | _ | x) | x
    · exact ⟨.ask (.perm _) .ret, ⟨rfl, h₁ .., fun _ => trivial⟩, rfl⟩
    · exact ⟨.ret _, trivial, rfl⟩
    · exact ⟨.ask (.side (.inl x)) .ret, ⟨rfl, h₂ .., fun _ => trivial⟩, rfl⟩
    · exact ⟨.ret _, trivial, rfl⟩
    · cases hx
    · cases hx
    · cases b
      · exact ⟨.ret _, trivial, rfl⟩
      · exact ⟨.ask (.test _) .ret, ⟨rfl, h₄ .., fun _ => trivial⟩, rfl⟩
  · rcases x with x | (((x | x) | x) | _ | x) | x
    exacts [⟨h₁ .., fun _ => trivial⟩, trivial, ⟨h₂ .., fun _ => trivial⟩, trivial, trivial, ⟨h₃ .., fun _ => trivial⟩,
      by cases b; exacts [trivial, ⟨h₄ .., fun _ => trivial⟩]]
theorem low_calls {n} (s c) (hD : Law.Calls (Sum.elim (fun _ => false) isLabel) D n) : Law.Calls Ask.req (M.low D s c) n := by
  refine Law.calls_map.2 (Modes.calls_serve (fun x b => ?_) hD _)
  rcases x with x | (((x | x) | x) | _ | x) | x
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, trivial, trivial, ⟨le_rfl, fun _ => trivial⟩,
    by cases b; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]]
omit M in
theorem generation {E : Env G R} {E₀ : Env Z V} (hE : Whole E) (hE₀ : Whole E₀) (M : ∀ g, Shaped L j νX A B S g) {q d h q' d' h' n}
    (b : Budget Prober.oracle isTest isInput isLabel D q d h q' d' h' n) (μ : ℕ) :
    |Ideal.ideally fun P => fresh (L P) (world E νX E₀) j (Ideal.fixing P D)| ≤
      keyedBound 1 μ n (Nat.card A.range) (Nat.card B.range) (card F) (work q (max d (n + 1 : ℕ)) h) (work q' d' (h' + 1 : ℕ)) := by
  simp only [Ideal.ideally, fresh, sub_div, Finset.sum_sub_distrib, ← pr_sample]
  have v := ((Via.assoc (E := E) (E' := .random νX) (E'' := E₀)).trans (Via.swap.onRight' E)).trans Via.unassoc
  rw [world, v.pr, v.pr]
  refine at_tables (Proof.whole_tabled (Proof.whole_beside hE hE₀) _) _ _ _ fun g => ?_
  intro f
  have tab := tabled (ν := νX) (Proof.whole_fixed (R := fun _ : Empty => Unit) fun _ => ())
  have fx (t) (p : Prog _ (Hashes R X U V) Prop) := fixed_twice t p (f' := f) (u := whole g t) (f := fun x =>
    ((Via.assocMap x).via (Via.onRight Proof.swap)).via Via.unassocMap) fun x => by
      rcases x with (x | x) | x <;> exact ⟨by first | trivial | exact fun _ => trivial, rfl⟩
  let N := M fun y => g (.inl y)
  rw [Proof.pr_eq tab (p' := sample (unif (S × F)) >>= fun a => Seal.real A B () (N.v a.1 a.2) (N.w a.1 a.2) id (N.read a.1 a.2) (N.low D a.1 a.2))
      fun t => by rw [fx]; simp only [← mean_ind_true, mean_fixed_sample]; exact real_fixed N D t,
    Proof.pr_eq tab (p := Prog.via f _) (p' := sample (unif (S × F)) >>= fun a => Prod.fst <$> Seal.idle A B () id (N.read a.1 a.2) (N.low D a.1 a.2))
      fun t => by rw [fx]; simp only [← mean_ind_true, mean_fixed_sample]; exact idle_fixed N D t]
  refine avg_le _ _ _ fun a => Seal.gap A B () _ _ id _ (o := all) injective_id (fun x => ⟨rfl, ?_⟩) (Proof.whole_fixed _)
    (low_counted N D _ _ b.perm (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl)
    (low_counted N D _ _ b.hash (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl) (low_calls N D _ _ b.ask) μ
  refine ext_mean fun φ => ?_
  rw [← mean_unif_congr (Equiv.funUnique (Fin 1) F).symm, ← N.even a.1 a.2 x, mean_map, mean_map]; rfl
end Vrf.Transparency.Post
