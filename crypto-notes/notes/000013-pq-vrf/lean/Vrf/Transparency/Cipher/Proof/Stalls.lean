import Vrf.Transparency.Cipher.Statement.Complete
import Vrf.Transparency.Cipher.Proof.Complete
import Vrf.Transparency.Cipher.Proof.Forms
import Vrf.Transparency.Quantum.Proof.HashedMore
/-! An honest proof fails only at a transcript whose counters all fail, and a quantum search for one costs the work. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Common.Subgaussian Fintype Vrf.Nizk Vrf.Vole Vrf.Qrom Vrf.Select Transparency.Lists Ctr
open scoped ENNReal
namespace Stalls
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z G α : Type} {V : Z → Type} {RG : G → Type}
theorem via_local {o : Z → Bool} {p : Prog Z V α} (h : p.Calls o 0) {f : (z : Z) → Prog Z V (V z)} (e : ∀ z, o z = false → f z = call z) :
    p.via f = p := by
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask x k ih =>
    have : o x = false := by simpa using h.1
    rw [Prog.via, e x this]; exact congrArg (Prog.ask x) (funext fun b => ih b (by simpa using h.2 b))
theorem search {O : Ops R Z V} {St W K : Type} {U : Outer R St W K} {N : System U.rel V (Proof O) K} {stuck} (hN : O.Searches U N stuck)
    [Fintype Z] [∀ z, Fintype (V z)] (ν : (z : Z) → PMF (V z)) {H : Type} {own' : Z → Option H} {bad : H → Prog Z V Prop} {ε : ℝ} (h0 : 0 ≤ ε)
    (loc : ∀ h, (bad h).Calls (fun z => own' z ≠ some h) 0) (rare : ∀ h, odds ν (bad h) (fun _ => none) ≤ .ofReal ε)
    (plain : ∀ h, NoDraw (bad h)) (dg : O.C.D → H) (tests : ∀ g h, stuck g h → val g (bad (dg h)))
    (quiet : ∀ s w, Law.Calls (fun z => (own' z).isSome) (O.before U s w) 0) {E : Env G RG} {a} (tab : Quantum.Tabled E a)
    {B : World RG V (St × W)} {q d h : ℕ} (hB : Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B) :
    N.incomplete (Core.beside E (.random ν)) B ≤ Core.work q d (h + 1) * ε := by
  let p := B.via Core.Proof.swap >>= fun x => Core.left (R' := RG) (O.before U x.1 x.2)
  let C : Select.Chain V (Option H) (J := 0) fun _ => Unit :=
    ⟨own', nofun, nofun, nofun, nofun, fun g _ k => ∃ h, k = some h ∧ val g (bad h)⟩
  have sw {β} (r : Prog Z V β) : (own r : World RG V β).via Core.Proof.swap = Core.left r := by rw [own, via_via]; rfl
  have one : (Core.beside E (.random ν)).law (B >>= fun x => own (N.prove x.1 x.2 >>= fun π => π.elim (pure false) (N.verify x.1)) >>=
      fun ok => pure (U.rel x.1 x.2 ∧ ok = false)) True ≤ passes ν E (Select.checked p fun y => Core.left (bad (dg y.2.1))) (·.2) := by
    have e : ((·.2) <$> Select.checked p fun y => Core.left (bad (dg y.2.1))) =
        (B >>= fun x => own (O.before U x.1 x.2) >>= fun y => own (bad (dg y.2.1))).via Core.Proof.swap := by
      simp only [Select.checked, p, via_bind, sw, _root_.map_bind, Functor.map_map, id_map', LawfulMonad.bind_assoc]
    rw [passes, e, ← Core.Proof.law_swap, Env.law_true, Env.law_true]
    refine mean_mono _ fun u _ => (hN.incomplete_le (.random ν) (Φ := fun h => odds ν (bad (dg h))) (fun h z u => (odds_step ..).le)
      (fun h u st => odds_one _ (plain _) fun g e => tests g h (st g e)) E B u).trans (le_of_eq ?_)
    rw [mean_lawWith_seq]
    refine mean_congr _ fun x _ => ?_
    rw [show (own (O.before U x.1.1 x.1.2) >>= fun y => own (bad (dg y.2.1)) : World RG V _) =
      own (O.before U x.1.1 x.1.2 >>= fun y => bad (dg y.2.1)) from (via_bind ..).symm]
    refine Eq.symm ((lawWith_beside_own E (.random ν) _ x.2 fun r => ind r.1).trans ?_)
    rw [mean_lawWith_seq]; rfl
  have two := Select.digestsAfter.1 Z G _ _ _ V RG 0 _ C ν E a Option.isSome p (fun y => Core.left (bad (dg y.2.1))) (·.2)
    (fun y => (nofun, some (dg y.2.1))) q d h ∅ (fun _ => False) ε 1 0 h0 one_pos le_rfl (by simp) nofun
    ⟨nofun, nofun, fun _ _ _ _ _ => id, fun _ _ _ ⟨_, e, _⟩ => ⟨e ▸ rfl, nofun⟩, fun g m k => ?_⟩ (fun _ _ => nofun) tab ?_ fun g _ y m t => ?_
  · refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg _) h0) (one.trans (two.trans_eq (congrArg _ ?_)))
    simp [chainBound, Real.sq_sqrt h0]
  · rcases k with _ | k; · simp [C]
    let f (z : Z) : Prog (C.Cell (some k)) (fun z => V z) (V z) := if e : own' z = some k then call (R := fun z : C.Cell (some k) => V z) ⟨z, e⟩ else pure (g z)
    have nd : NoDraw ((bad k).via f) := noDraw_via (fun z => by unfold f; split; exacts [fun _ => trivial, trivial]) (plain k)
    refine le_trans (le_of_eq ?_) (rare k)
    have := mix_part ν (f := Subtype.val (p := fun z => own' z = some k)) Subtype.val_injective _ ((bad k).via f)
    rw [via_via, via_local (loc k) fun z e => by
      have e : own' z = some k := by simpa using e
      simp only [f, dif_pos e, via_call]] at this
    rw [Vole.odds, show mean (lawWith (ro ν) (bad k) fun _ => none) (fun r => ind r.1) = mean ((Env.random ν).law (bad k)) ind by
      rw [Env.mean_law]; exact (mean_pure (fun _ => none : Common.Tab V) fun s => mean (lawWith (ro ν) (bad k) s) fun r => ind r.1).symm, this, Qrom.law_random_pi, mean_bind]
    refine mean_congr _ fun w _ => ?_
    rw [fixed_eq_val w nd, mean_pure, val_via]
    refine ind_congr ?_
    simp only [C, Option.some.injEq, exists_eq_left']
    congr! 2 with z; simp only [Select.Chain.put, f]; split <;> rfl
  · refine Counted.mono (Counted.bind (n := 0) ?_ fun x : St × W => calls_left (quiet x.1 x.2)) le_rfl le_rfl le_rfl le_rfl
    have := Vole.counted_via hB (a' := Sum.elim Qrom.all a) (o' := Sum.elim (Option.isSome ∘ own') fun _ => false) (k := 1) (f := Core.Proof.swap)
      (fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => Hop.calls_one _)
      fun | .inl _, u => ⟨u, le_rfl, fun _ => trivial⟩ | .inr _, _ => ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩
    rwa [one_mul, one_mul] at this
  · simp only [Select.checked, ← left_map] at m
    rw [law_then E g p fun _ => noDraw_map _ (plain _)] at m
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [val_map] at t ⊢
    exact .inr ⟨nofun, _, rfl, t⟩
/-- Completeness against quantum queries. -/
def Fills {S W P K : Type} {rel : S → W → Prop} (Γ : System rel V P K) (E₀ : Env Z V) (ε : ℝ) : Prop :=
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) a B (q d h : ℕ), Quantum.Tabled E a → Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
    Γ.incomplete (Core.beside E E₀) B ≤ Core.work q d (h + 1) * ε
theorem hashed_fills {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e : X.Tops ≃ T.Tops} {C : X.Chain R} {sa co short}
    (hT : T.Correct short) (qT : ∀ σ a δ, (T.grow σ a δ).Calls (·.digest.isSome) 0) (hC : C.Known) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    {St W K : Type} {U : Outer R St W K} (hU : U.Honest) (hK : U.Carries) (F once t) [Fintype (Pt R X)] (ν : (z : Pt R X) → PMF z.Ans)
    (same : ∀ h i, Vole.odds ν (miss R short h i) (fun _ => none) = Vole.odds Pt.law (miss R short h i) fun _ => none) :
    Fills ((hashed T e C sa co).system F U once t) (.random ν)
      ((1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) ^ X.counters) := by
  intro G RG E a B q d h tab hB
  obtain ⟨hP, hQ, dg, n, hd⟩ := hC.facts
  have hO : (hashed T e C sa co).Plain := hashed_plain hP
  have p0 := invalid_nonneg (X := X) short
  refine search (Ops.searches hT hO (accepted _ _ _ _ _ _ hS hR hT hO) hU hK F once t) ν (own' := Pt.digest)
    (bad := fun h => allOf (miss R (X := X) short h) (List.finRange _)) (pow_nonneg p0 _)
    (fun h => calls_allOf fun i _ => calls_miss (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial])) (fun h => ?_)
    (fun h => noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _) dg
    (fun g h st => (val_allOf ..).2 fun i _ => by rw [miss, val_map]; exact hd h i ▸ st (i.cast n))
    (fun s w => (hashed_quiet (e := e) (sa := sa) (co := co) qT hQ U s w).law) tab hB
  rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial])) (List.nodup_finRange _),
    ENNReal.ofReal_pow p0]
  simp only [same, odds_miss]
  simp
theorem counted_world {Z' : Type} {V' : Z' → Type} (ι : Into V V') {a q d h} {B : World RG V' α}
    (hB : Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B) :
    Counted (Sum.elim (Sum.elim a Qrom.all) Qrom.all) Sum.isRight 1 q d h (ι.world B) := by
  have := Vole.counted_via hB (a' := Sum.elim (Sum.elim a Qrom.all) Qrom.all) (o' := Sum.isRight) (k := 1) (f := fun
      | .inl g => call (R := Two (Two RG (Into.Rest.Val ι)) V) (Sum.inl (Sum.inl g))
      | .inr y => ι.hash (fun z => call (Sum.inr z)) (fun y => call (Sum.inl (Sum.inr y))) y)
    (fun | .inl _ => Hop.calls_call _ le_rfl
         | .inr y => by refine Into.calls_hash (n := 1) _ (fun _ => ?_) (fun _ => ?_) y <;> exact Hop.calls_one _)
    fun | .inl _, u => ⟨u, le_rfl, fun _ => trivial⟩
        | .inr y, _ => by
          induction y using ι.cases with
          | h z => dsimp only; rw [Into.hash_e]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
          | h' y => dsimp only; rw [Into.hash_rest]; exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩
  rw [one_mul, one_mul] at this
  unfold Into.world
  convert this using 2
theorem rom_eq (E : Env G RG) (ν : (z : Z) → PMF (V z)) : rom E ν = Core.beside E (.random ν) := by
  simp only [rom, Core.beside]
  congr 1
  · exact congrArg _ (funext fun _ => (PMF.pure_map ..).symm)
  · funext c s; cases c <;> rfl
theorem pi_fills {I : Type} [Fintype I] {S W P K Z : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
    (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) {ν : (i : I) → (z : Z i) → PMF (V i z)} [∀ i, Nonempty (S i × W i)] [∀ i, Finite (Z i)]
    {ε : I → ℝ} (H : ∀ i, Fills (Γ i) (.random (ν i)) (ε i)) : Fills (System.pi Γ) (.random fun z => ν z.1 z.2) (∑ i, ε i) := by
  intro G RG E a B q d h tab c
  let f (i) (x : (Σ i, S i) × Σ i, W i) : S i × W i := ((pick i x.1).bind fun s => (pick i x.2).map (s, ·)).getD (Classical.arbitrary _)
  rw [Finset.mul_sum, ← rom_eq]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => ((part V i).incomplete_eq (Γ i) E (ν' := fun z => ν z.1 z.2) (fun _ => PMF.map_id _)
    (f i <$> B)).trans_le ?_); swap
  · have : Finite (part V i).Rest := inferInstanceAs (Finite {_y : Σ i, Z i // _})
    rw [rom_eq E]; erw [rom_eq]; exact H i _ _ _ _ _ q d h (Shapes.tabled_beside tab _) (counted_world _ (c.map _))
  simp only [System.incomplete, bind_map_left]
  refine pr_bind_le_sum _ B fun ⟨⟨i, s⟩, w⟩ => ⟨i, ?_⟩
  cases e : pick i w with
  | none => exact below_of_not (Hop.leaves_bind (Hop.leaves_true _) fun _ _ ⟨⟨_, a, _⟩, _⟩ => by simp_all) _
  | some w' =>
    obtain rfl := pick_eq.1 e
    have : ((System.pi Γ).prove ⟨i, s⟩ ⟨i, w'⟩ >>= fun π => π.elim (pure false) ((System.pi Γ).verify ⟨i, s⟩)) =
        ((Γ i).along (part V i)).prove s w' >>= fun π => π.elim (pure false) (((Γ i).along (part V i)).verify s) := by
      rw [System.pi_prove, bind_map_left]; exact bind_congr fun π => by cases π; exacts [rfl, System.pi_verify ..]
    simp only [this, f, pick_self, Option.bind_some, Option.map_some, Option.getD_some]
    exact .right _ fun _ => .pure (And.imp_left fun ⟨_, a, b⟩ => Option.some.inj a ▸ b)
theorem joined_fills {S W I : Type} [Fintype I] {rel : S → W → Prop} (A : I → Piece rel) {ε : ℝ}
    (H : ∀ i, Finite (A i).Z ∧ Nonempty (A i).St ∧ Fills (A i).Γ (.random (A i).law) ε) (E : Env G RG) {a B} {q d h : ℕ}
    (tab : Quantum.Tabled E a) (c : Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B) (l : Leaves (fun x => ∃ i t, (A i).claim t = x.1) B)
    (ne : Nonempty (S × W)) : (joined A).incomplete (Core.beside E (.random (joinedLaw A))) B ≤ card I * (Core.work q d (h + 1) * ε) := by
  obtain ⟨s, w⟩ := ne
  let Γ : (o : Option I) → System (fun s w => o.isSome ∧ (orIdle A o).r s w) (orIdle A o).V (orIdle A o).P W :=
    fun o => { (orIdle A o).Γ with }
  have : ∀ o, Nonempty ((orIdle A o).St × W) := fun o => by
    cases o; exacts [⟨s, w⟩, (H _).2.1.elim fun t => ⟨t, w⟩]
  have : ∀ o, Finite (orIdle A o).Z := fun o => by cases o; exacts [inferInstanceAs (Finite Empty), (H _).1]
  have := pi_fills Γ (ν := fun o => (orIdle A o).law) (ε := fun o => o.elim 0 fun _ => ε) (fun o G RG E a B q d h tab c => by
    cases o with
    | none => exact (pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => by
        exact fun y => by simp at y)).trans_le (by simp)
    | some i => simp only [System.incomplete, Option.isSome_some, true_and]; exact (H i).2.2 G RG E a B q d h tab c)
    G RG E a ((toParts A).both <$> B) q d h tab (c.map _)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  refine le_trans (le_of_eq ?_) (this.trans_eq (mul_left_comm ..))
  simp only [System.incomplete, bind_map_left]
  refine congrArg _ (Nizk.bind_congr_leaves l fun x ⟨i, t, e⟩ => congrArg _ (funext fun ok => congrArg (pure <| · ∧ _) (propext ?_)))
  have p : (place A x.1).1.isSome := by rw [place, dif_pos ⟨⟨i, t⟩, e⟩]; rfl
  refine ⟨fun r => let ⟨v, a, b⟩ := (toParts A).rel_wit _ _ r; ⟨v, a, p, b⟩, fun ⟨v, a, _, b⟩ => ?_⟩
  exact (congrArg _ ((turnAt A x.1).symm_apply_apply x.2)).mp ((toParts A).rel_fro x.1 _ ⟨v, a, b⟩)
theorem counted_right {Z' : Type} {V' : Z' → Type} {a q d h} {B : World RG V α} (hB : Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B)
    {f : (z : Z) → Prog Z' V' (V z)} (hf : ∀ z, Reads Qrom.all Qrom.all (f z) 1) :
    Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h (B.via (onRight f)) := by
  have own' {β} {p : Prog Z' V' β} {n} (r : Reads Qrom.all Qrom.all p n) : Reads (Sum.elim a Qrom.all) Sum.isRight (own p : World RG V' β) n ∧
      Law.Calls Sum.isRight (own p : World RG V' β) n := by
    induction p generalizing n with
    | ret => exact ⟨trivial, trivial⟩
    | draw => exact r.elim
    | ask x k ih => exact ⟨⟨rfl, r.2.1, fun v => (ih v (r.2.2 v)).1⟩, r.2.1, fun v => (ih v (r.2.2 v)).2⟩
  have := Vole.counted_via hB (a' := Sum.elim a Qrom.all) (o' := Sum.isRight) (k := 1) (f := onRight f)
    (fun | .inl _ => Hop.calls_call _ le_rfl | .inr z => (own' (hf z)).2)
    fun | .inl _, u => ⟨u, le_rfl, fun _ => trivial⟩ | .inr z, _ => (own' (hf z)).1
  rwa [one_mul, one_mul] at this
theorem held_same {X : Space (S := S)} {short} [Fintype (Pt R X)] (A : Set (Pt R X)) (m : (z : Pt R X) → z.Ans) (hA : ∀ z, z.trial.isSome → z ∈ A) (h i) :
    Vole.odds (heldLaw Pt.law A m) (miss R short h i) (fun _ => none) = Vole.odds Pt.law (miss R short h i) fun _ => none := by
  have o (ν) (q : Run X R Prop) : Vole.odds ν q (fun _ => none) = mean ((Env.random ν).law q) ind := by
    rw [Env.mean_law]; exact (mean_pure (fun _ => none : Common.Tab _) fun s => mean (lawWith (ro ν) q s) fun r => ind r.1).symm
  rw [o, o, ← law_held]
  simp only [miss, lastCall, at', Common.via_map, via_bind, via_call, via_ite, via_pure, held, hA (.grind h i) rfl, hA (.delta h i) rfl, if_true]
theorem grown_fills (F : Ciphered) [Fintype F.Pts] (sh) {St W K P : Type} {rel : St → W → Prop} (Γ : System rel F.Ans P K) {ε}
    (H : ∀ m : (z : F.Pts) → z.Ans, Fills Γ (.random (heldLaw Pt.law {c | treeAt F c = false} m)) ε) :
    Fills (bare rel (fun s w => (Γ.prove s w).via (growAt F sh)) fun s π => (Γ.verify s π).via (growAt F sh))
      (Core.beside (Core.idealCipher (F.Seed × F.A) F.Seed) (.random Pt.law)) ε := by
  intro G RG E a' B q d h tab hB
  refine ((mix_table _ _ _).beside E).le fun u => ((mix_mask Pt.law {c | treeAt F c = false}).beside E).le fun g => ?_
  let t : (c : Cp F) → F.Seed := fun x => Core.both (u x.1) x.2
  let m (c : F.Pts) : c.Ans := val (Math.join t g) (growAt F sh c)
  have a (c) : ((growAt F sh c).via (Math.fill t)).via (mask F g) = held {c | treeAt F c = false} m c := by
    cases c with
    | node => exact (if_neg (by simp [treeAt])).symm
    | leaf σ i j s =>
      refine .trans ?_ (if_neg (by simp [treeAt])).symm
      simp only [m, growAt, val_map, val_all]
      simp only [Common.via_map, Vole.all, via_each, encAt, via_call, Math.fill, via_pure, each_pure, map_pure, Equiv.symm_apply_apply]
      rfl
    | _ => exact ((via_call ..).trans (mask_off F (by simp [treeAt]))).trans (if_pos rfl).symm
  have b (c) : (mask F g c).via (held {c | treeAt F c = false} m) = mask F g c := by
    by_cases h : treeAt F c
    · rw [mask_on F h]; rfl
    · rw [mask_off F h, via_call]; exact if_pos (by simpa using h)
  let B' := (B.via (onRight (Math.fill t))).via (onRight (mask F g))
  have c : Counted (Sum.elim a' Qrom.all) Sum.isRight 1 q d h B' := counted_right (counted_right hB fun x => by
      rcases x with x | x; exacts [trivial, ⟨rfl, le_rfl, fun _ => trivial⟩]) fun x => by
    simp only [Ctr.mask]; split; exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial]
  refine le_of_eq_of_le ?_ (H m G RG E a' B' q d h tab c)
  rw [System.incomplete, Env.Pr, Env.Pr]
  rw [← beside_via (law_held Pt.law {c | treeAt F c = false} m)]
  refine congrArg (fun p => ((Core.beside E (.random Pt.law)).law p True).toReal) (?_ : (Prog.via (onRight (Math.fill t)) _).via (onRight (mask F g)) = _)
  have e : B'.via (onRight (held {c | treeAt F c = false} m)) = B' := by
    refine (via_via ..).trans (congrArg (Prog.via · _) (funext fun x => ?_))
    rcases x with x | x; rfl
    exact (own_onRight ..).trans (congrArg own (b x))
  have a₁ {β} (p : Prog _ F.Ans β) : ((p.via (growAt F sh)).via (Math.fill t)).via (mask F g) = p.via (held {c | treeAt F c = false} m) := by
    rw [via_via _ _ p, via_via _ _ p]; exact congrArg (Prog.via · p) (funext a)
  simp only [via_bind, own_onRight, via_pure, e, bare, a₁]
  refine bind_congr fun x => congrArg (· >>= _) (congrArg own (bind_congr fun π => ?_))
  cases π; exacts [rfl, a₁ _]
theorem part_fills {S W C I : Type} {VC : C → Type} {rel : S → W → Prop} [Fintype I] [Nonempty W] (A : I → Part rel VC)
    (X : Env C VC) (E : Env G RG) {a} {q d h : ℕ} {ε : I → ℝ} (tab : Quantum.Tabled E a)
    (H : ∀ i, Fills (A i).Γ ((A i).alone X) (ε i)) {B}
    (l : Leaves (fun x : S × W => ∃ i t, (A i).claim t = x.1) B) (c : Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B) :
    (Part.system A).incomplete (Core.beside E (Part.env A X)) B ≤ ∑ i, Core.work q d (h + 1) * ε i := by
  have ne (i) : Nonempty (A i).St := (A i).ne.map (·.1)
  let out (i) (x : S × W) : (A i).St × W := (((Part.spot A x.1).bind (pick i)).map fun t => (t, (A i).turn t x.2)).getD (Classical.arbitrary _)
  let run (x : S × W) : World RG (Part.Ans A) Bool := own ((Part.system A).prove x.1 x.2 >>= fun π => π.elim (pure false) ((Part.system A).verify x.1))
  let ev (i) : World RG (Part.Ans A) Prop := B >>= fun x => run x >>= fun ok => pure ((rel x.1 x.2 ∧ ok = false) ∧ (Part.spot A x.1).map (·.1) = some i)
  have split : (Part.system A).incomplete (Core.beside E (Part.env A X)) B ≤ ∑ i, (Core.beside E (Part.env A X)).Pr (ev i) := by
    rw [System.incomplete, bind_congr_leaves l (g := fun x => run x >>= fun ok => pure ((rel x.1 x.2 ∧ ok = false) ∧ (Part.spot A x.1).isSome))
      fun x ⟨i, t, e⟩ => by rw [Part.spot, dif_pos ⟨⟨i, t⟩, e⟩]; simp only [run, Option.isSome_some, and_true]]
    simp only [pr_mean]
    have n (p : PMF Prop) : mean p ind ≠ ⊤ := mean_ind_ne_top _ id
    rw [← ENNReal.toReal_sum fun i _ => n _]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => n _) ?_
    simp only [ev, Env.mean_law, bind_eq, lawWith_bind, Common.mean_bind, ← mean_sum]
    refine mean_mono _ fun s _ => mean_mono _ fun x _ => mean_mono _ fun r _ => ?_
    simp only [pure, lawWith, mean_pure]
    cases e : Part.spot A x.1.1 with
    | none => simp
    | some y => exact le_trans (by simp) (Finset.single_le_sum (f := fun i => ind (_ ∧ Option.map (·.1) (some y) = some i))
        (fun _ _ => zero_le) (Finset.mem_univ y.1))
  refine split.trans (Finset.sum_le_sum fun i _ => (Part.mix A i X E).le fun g => ?_)
  refine le_trans ?_ (H i _ _ E a (out i <$> B.via (onRight (Part.dn A i g))) q d h tab ((counted_right c fun x => ?_).map _))
  · rw [System.incomplete, bind_map_left]
    simp only [ev, run, via_bind, own_onRight, via_pure]
    refine Vole.pr_bind_mono _ _ fun ⟨s, w⟩ u => ?_
    by_cases e : (Part.spot A s).map (·.1) = some i
    · obtain ⟨⟨i', t⟩, e', rfl : i' = i⟩ := Option.map_eq_some_iff.1 e
      have r : rel s w ↔ (A i').r t ((A i').turn t w) := Part.claim_spot A e' ▸ ((A i').iff t w).symm
      simp only [out, Part.system, bare, e', pick, dif_pos, Option.elim_some, Option.bind_some, Option.map_some, Option.getD_some, Common.via_map,
        Part.up_self, bind_map_left, and_true, r]
      refine le_of_eq (congrArg (fun p => mean (lawWith _ (own (_ >>= p) >>= _) u) _) (funext fun π => ?_))
      cases π; rfl
      simp only [Option.map_some, Option.elim_some, dif_pos, Part.up_self]
    · simp only [bind_eq, lawWith_bind, Common.mean_bind]
      exact (le_of_eq (by simp [e, lawWith, pure])).trans zero_le
  · rcases x with x | ⟨j, z⟩
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
    by_cases h : j = i
    · subst h; simp only [onRight, Part.down_self]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
    · simp only [onRight, Part.down_other A h]; trivial
theorem laid_fills {F : Vole.Whole} {K : Blocks F} {Key Pub U Y S : Type} {C : Keys F.G.K Key Pub U Y} (e : C.Exact (F.dm + 1))
    {rel : S → Key × Key → Prop} {I : Type} {J : I → Job C rel} (a : (i : I) → Laid K (J i)) (p : Sized F) (i) :
    Fills ((a i).part e).Γ (((a i).part e).alone (cipher F)) F.faker.stuck := by
  intro G RG E a' B q d h tab c
  let _ := (a i).fin; let _ := (a i).ne
  let Y := (a i).Y; let u := use F e (J i)
  have := @grown_fills Y.form Y.points (fun σ => ((), σ.2)) _ _ _ _ _ (Y.form.ops.system Y.form.faker u.outer False 0) _
    (fun m => @hashed_fills _ _ _ _ _ _ _ _ _ (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _)
      (fun _ _ _ => quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ =>
        quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ => trivial) (.inr ⟨_, rfl⟩) p.exact
      ((((J i).live F).fit e p.two).graded p) _ _ _ _ (Use.honest' u) (Use.carries u) _ _ _ Y.points _
      (@held_same _ _ _ _ Y.points _ m fun z h => by cases z <;> first | rfl | cases h)) G RG E a' B q d h tab c
  rw [← Y.grow_eq] at this
  refine le_of_eq_of_le ?_ (this.trans_eq (by rw [stuck F]; rfl))
  refine (Prog.Same.right _ fun x => .left (.via (?_ : Prog.Same _ _) _) _).pr _
  refine (Prog.Same.left (Prog.Same.via (Prog.Same.sample_pure ((blank u).str x.1 x.2, (blank u).say x.1 x.2)
    fun y => Y.form.ops.prove (x.1, y.2) y.1).symm _) _).trans (.right _ fun π => .of_eq ?_)
  cases π; rfl
  exact congrArg (Prog.via Y.grow) (if_pos trivial).symm
end Stalls
open Stalls in
theorem formsComplete : FormsComplete := fun F Key Pub U Y S I _ C e rel J r φ G RG E a B q d h p hJ ⟨x₀⟩ tab c l => by
  have := p.nodes
  have : Nonempty Key := ⟨x₀.2.1⟩
  have st (i) : Finite (((J i).live F).lists C).St := have := (hJ i).1; inferInstanceAs (Finite {_s : (J i).A.St // _})
  have fz (i) := Trees.finite_points (F := F) (L := ((J i).live F).lists C)
  have fills (i) {Ch : (wrap F (((J i).live F).lists C)).X.Chain (((J i).live F).lists C).rel} (k : Ch.Known) (K once t) :
      Fills ((wholeOps F.G (wrap F (((J i).live F).lists C)).z F.tree F.cap Ch (wrap F _).sa (wrap F _).co).system K (use F e (J i)).outer once t)
        (.random Pt.law) F.faker.stuck := by
    rw [stuck F]
    exact @hashed_fills _ _ _ _ _ _ _ _ _ (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _)
      (fun _ _ _ => quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ =>
        quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ => trivial) k p.exact
      ((((J i).live F).fit e p.two).graded p.toSized) _ _ _ _ (Use.honest' _) (Use.carries _) K once t (@Fintype.ofFinite _ (fz i)) _ fun _ _ => rfl
  cases φ with
  | digests => exact joined_fills (fun i => (J i).piece F e) (fun i => ⟨fz i, (hJ i).2, fills i (.inl rfl) _ _ _⟩) E tab c l ⟨x₀⟩
  | running w => exact joined_fills (fun i => runningPiece F e (J i) (w i)) (fun i => ⟨fz i, (hJ i).2, fills i (.inr ⟨_, rfl⟩) _ _ _⟩) E tab c l ⟨x₀⟩
  | trees K b => exact (part_fills _ _ E tab (laid_fills e b p.toSized) l c).trans_eq (by simp)
  | numbered K b =>
    have := answers_of (Part.env (fun i => (b i).part e) (cipher F))
    refine ((numbers _ _ _ _ _ _ _ rel _ (Part.tester fun i => (b i).part e) (Part.env _ (cipher F))).2.2.2 _ _ _ B).trans_le
      ((part_fills _ _ E tab (laid_fills e b p.toSized) (Hop.leaves_bind l fun x ⟨i, t, y⟩ => ?_) (c.bind (n := 0) fun _ => ?_)).trans_eq (by simp))
    · intro ν
      show ∃ i t, ((b i).part e).claim t = (x.1, ν)
      exact ⟨i, Subtype.mk (t.1, ν) t.2, Prod.ext y rfl⟩
    · exact fun _ _ => trivial
end Vrf.Transparency.Post
