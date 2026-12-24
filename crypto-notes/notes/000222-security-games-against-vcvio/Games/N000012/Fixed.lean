import StatelessSigner.Statements
import Games.Layer.Tape
import Games.N000012.Served
import Games.N000012.Void
/-! Note 000012, the stateless hash signer with fixed functions: Theorems A and C bound EUF-CMA. -/
open Sylvanite Sylvanite.Quantum ENNReal Finset Classical HashSigs HashSigs.Par BigOperators Games.N000012.Registers
open HashSigs.QuantumForgery (Hs)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012
section
variable {T U K O M S Y A Z : Type} [Fintype T] [Nonempty T] [Fintype U] [Nonempty U] [Nonempty K] [Nonempty Z]
  (C : Calls Void U K O M S Y A) {F : Functions Void T U K O M S} (μ : PMF O)

/-- The forger asks for all keys and then runs; for each signature it draws the option. -/
def Calls.asks (B : Forger Empty Void M (U → K) (Option S)) : Comp Y (fun _ => A) (M × Option S) :=
  (readAll (fun u => .query (C.key u) fun a => .pure (C.pub a)) univ.toList).bind fun pk => (B pk).subst fun
    | .inr m => .sample μ fun o => .query (C.sign o m) fun a => .pure (C.sig a)

/-- A program whose coins are fixed as a decision tree; it outputs `s₀` in place of `none`. -/
def tree (s₀ : S) (out : M × S → Z) : Dice Y (fun _ => A) (M × Option S) → Tree Y A Z
  | .pure o => .ret (out (o.1, o.2.getD s₀))
  | .unif _ k => tree s₀ out (k 0)
  | .query y k => .ask y fun a => tree s₀ out (k a)

/-- The tree as a strategy of the note: after its last call it asks for a key. -/
def Calls.next (τ : Tree Y A Z) : Hs Y A → Y := τ.adv (C.key (Classical.arbitrary U))

theorem readAll_subst {Y' RY RY'} (h : U → Comp Y RY K) (g : ∀ y, Comp Y' RY' (RY y)) (l) :
    (readAll h l).subst g = readAll (fun u => (h u).subst g) l := by
  induction l with
  | nil => rfl
  | cons u l ih => exact (subst_bind g (h u) _).trans (congrArg _ (funext fun r => (subst_bind g (readAll h l) _).trans (congrArg (Comp.bind · _) ih)))

theorem plays_classical (B : Forger Empty Void M (U → K) (Option S)) :
    C.plays μ (classical B) = (C.asks μ B).subst fun y => .query (.inr y) .pure := by
  simp only [Calls.plays, Calls.asks, classical, subst_bind, subst_subst]
  congr 1
  · rw [readAll_subst]; rfl
  · funext pk; congr; funext x; obtain x | m := x; exacts [x.elim, rfl]

theorem cost_asks (w : Y → ℕ) (a : ℕ) (h₁ : ∀ u, w (C.key u) ≤ a) (v) (h₂ : ∀ o m, w (C.sign o m) ≤ v (.inr m))
    {B : Forger Empty Void M (U → K) (Option S)} {n} (hB : ∀ pk, (B pk).Cost v n) : (C.asks μ B).Cost w (a * Fintype.card U + n) := by
  have keys (l : List U) : (readAll (fun u => (.query (C.key u) fun a => .pure (C.pub a) : Comp Y (fun _ => A) K)) l).Cost w (a * l.length) := by
    induction l with
    | nil => exact .pure _ _
    | cons u l ih => exact cost_bind (n := a) (cost_query.2 ⟨h₁ u, fun _ => .pure _ _⟩) (fun _ => (cost_map ..).2 ih) |> (by rw [List.length_cons, Nat.mul_succ, add_comm]; exact ·)
  refine cost_bind (by simpa using keys univ.toList) fun pk => cost_subst (fun x => ?_) (hB pk)
  obtain x | m := x
  exacts [x.elim, .sample _ _ _ fun o => cost_query.2 ⟨h₂ o m, fun _ => .pure _ _⟩]

theorem tree_cost (s₀ : S) (out : M × S → Z) {c : Comp Y (fun _ => A) _} {d} (h : Fix c d) {w n} (hc : c.Cost w n) (g) :
    (((tree s₀ out d).tr g).map w).sum ≤ n := by
  induction h generalizing n with
  | pure a => exact Nat.zero_le _
  | sample p k b d _ ih => exact ih (cost_sample.1 hc b)
  | query y k k' _ ih => have := ih _ ((cost_query.1 hc).2 (g y)); have := (cost_query.1 hc).1; simp only [tree, Tree.tr, List.map_cons, List.sum_cons]; omega

theorem tree_run {σ} (s₀ : S) (out : M × S → Z) {c : Comp Y (fun _ => A) _} {d} (h : Fix c d) (g : Y → A) (ψ : σ) (θ : Hs Y A) : ∃ o,
    (dice d).run (fun y s => PMF.pure (g y, s.1, (y, g y) :: s.2)) (ψ, θ) =
      PMF.pure (o, ψ, (((tree s₀ out d).tr g).map fun y => (y, g y)).reverse ++ θ) ∧ (tree s₀ out d).val g = out (o.1, o.2.getD s₀) := by
  induction h generalizing θ with
  | pure a => exact ⟨a, rfl, rfl⟩
  | sample p k b d _ ih => exact ih θ
  | query y k k' _ ih => obtain ⟨o, e, e'⟩ := ih (g y) ((y, g y) :: θ); exact ⟨o, (PMF.pure_bind ..).trans (e.trans (by simp [tree, Tree.tr])), e'⟩

variable {C μ} {X : Scheme Empty Void M (U → K) T (Option S)}

/-- A forger with `s` signing queries, its coins and options fixed, is a strategy of the note that has at most `s` signatures made against any answers.
It wins at least as often, if a valid signature on a fresh message wins after no other calls. -/
theorem fixed (hX : F.Computes μ X) {g : T → Y → A} (h : ∀ f t, C.Serves F (g t) f t) (s₀ : S) (out : M × S → Z)
    (B : Forger Empty Void M (U → K) (Option S)) {s} (hs : ∀ pk, (B pk).Cost signs s) : ∃ d, FixesOne (C.asks μ B) d ∧
      let θ (f : Y → A) := run (C.next (tree s₀ out d)) (fun _ => f) (Fintype.card U + s)
      (∀ f (β : Type) (call : β → Y), call.Injective → (∀ x, (C.msg (call x)).isSome) → {x | asked (θ f) (call x)}.ncard ≤ s) ∧
      ∀ Win : T → Z → Hs Y A → Prop, (∀ f t o η, F.ok f (F.pub f t) o.1 o.2 → o.1 ∉ C.signed η → (∀ x ∈ η, C.Made x.1) → Win t (out o) η) →
        (chance (X.euf B)).toReal ≤ pr fun x : (∀ q, Void q) × T => Win x.2 ((tree s₀ out d).out (θ (g x.2))) (θ (g x.2)) := by
  have e := euf_plays hX (g := fun ω => g ω.2) (fun ω => h ..) (classical B)
  simp only [meaning_classical, plays_classical, run_subst, Comp.run, served, PMF.pure_bind] at e
  obtain ⟨d, hd, le⟩ := exists_fixes (PMF.uniformOfFintype ((∀ q, Void q) × T)) (fun _ => ())
    (fun ω y (s : Ket Unit × Hs Y A) => PMF.pure (g ω.2 y, s.1, (y, g ω.2 y) :: s.2)) (fun _ => (⟨fun _ => 1, by simp⟩, []))
    (g := fun ω (o : (M × Option S) × _) => if o.1.1 ∉ C.signed o.2.2 ∧ ∃ σ ∈ o.1.2, F.ok ω.1 (F.pub ω.1 ω.2) o.1.1 σ then 1 else 0)
    (fun _ _ => by split <;> simp) fun _ => C.asks μ B
  have res (f) := (tree s₀ out (d ())).run_res (C.key (Classical.arbitrary U)) f (Fintype.card U + s) (by
    simpa using tree_cost s₀ out (hd.1 ()) (cost_asks C μ (fun _ => 1) 1 (fun _ => le_rfl) signs (fun _ _ => le_rfl) hs) f)
  have ne {y} (m : (C.msg y).isSome) : y ≠ C.key (Classical.arbitrary U) := by rintro rfl; simp [C.msg_key] at m
  refine ⟨d (), hd, fun f β call inj some => ?_, fun Win win => ?_⟩
  · refine le_trans (le_of_eq (congrArg _ (Set.ext fun x => ((res f).2 _ (ne (some x))).trans (by simp [asked]))))
      ((ncard_le (C := C) (((tree s₀ out (d ())).tr f).map fun y => (y, f y)) call inj some).trans (le_trans (le_of_eq ?_)
        ((tree_cost s₀ out (hd.1 ()) (cost_asks C μ (fun y => (C.msg y).isSome.toNat) 0 (by simp [C.msg_key]) signs (by simp [C.msg_sign, signs]) hs) f).trans_eq (by simp))))
    induction (tree s₀ out (d ())).tr f with
    | nil => rfl
    | cons y l ih => cases c : C.msg y <;> simp_all [Calls.signed, add_comm]
  · refine toReal_le_of_le_ofReal (expect_nonneg fun _ _ => by positivity) (e.trans_le (le.trans ?_))
    rw [pr, expect_eq_sum_div_card, card_univ, ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos),
      ofReal_sum_of_nonneg fun _ _ => by positivity, Ex, tsum_fintype, div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun ω _ => ?_
    obtain ⟨o, r, v⟩ := tree_run s₀ out (hd.1 ()) (g ω.2) (⟨fun _ => 1, by simp⟩ : Ket Unit) []
    rw [mul_comm, PMF.uniformOfFintype_apply, ofReal_natCast]
    erw [r, Ex_pure]
    refine mul_le_mul_left ?_ _
    split
    · rename_i w; obtain ⟨w, σ, hσ, ok⟩ := w
      have made := tree_cost s₀ out (hd.1 ()) (cost_asks C μ (fun y => if C.Made y then 0 else 1) 0 (by simp [Calls.Made]) (fun _ => 0)
        (fun o m => (if_pos (.inr (.inr ⟨o, m, rfl⟩))).le) fun _ => cost_zero _) (g ω.2)
      rw [if_pos, ofReal_one]
      erw [(res _).1, v]
      refine win ω.1 _ _ _ (by rwa [show o.2 = some σ from hσ]) (fun m => w ?_) fun x hx => by_contra fun no => ?_
      · obtain ⟨x, hx, m⟩ := List.mem_filterMap.1 m
        exact List.mem_filterMap.2 ⟨(x.1, g ω.2 x.1), by simpa using ((res _).2 _ (ne (by simp [m]))).1 ⟨_, hx⟩, m⟩
      · have := ((res _).2 x.1 fun c => no (.inr (.inl ⟨_, c⟩))).1 ⟨_, hx⟩
        simpa [no] using (List.le_sum_of_mem (List.mem_map_of_mem this)).trans made
    · exact zero_le
end

namespace Fixed
variable {Γ Val Out U Seed K P O M R : Type} {π : Par Γ Val Out Val} [Inhabited Γ] [Inhabited Val]

/-- The scheme for the keys `U`: a public key is the root with the parameter. -/
def functions (F : Fns π Seed K P O M R) (U : Type) : Functions Void (U → Seed) U (Out × P) O (U × M) (P × R × π.Body) where
  pub _ t u := (F.vk (t u), (F.B11 (t u)).2.2)
  sign _ t o m := F.sign (t m.1) o m.2
  ok _ pk m σ := π.Vf F.Hc F.H8 (pk m.1).1 m.2 σ

/-- Signatures verify. -/
theorem verifies (F : Fns π Seed K P O M R) (f t o m σ) (h : (functions F U).sign f t o m = some σ) : (functions F U).ok f ((functions F U).pub f t) m σ :=
  MainStatements.correct π _ _ _ _ _ _ _ h

def calls [Nonempty (Out × P)] : Calls Void U (Out × P) O (U × M) (P × R × π.Body) (MarkingChances.Qry (π.ty U Seed K P O M R Unit)) (GAns π Seed P R) where
  hash := nofun
  value := nofun
  key u := .pub u
  pub | .key vk p => (vk, p) | _ => Classical.arbitrary _
  sign o m := .sign m.1 o m.2
  sig | .sig σ => σ | _ => none
  msg | .sign u _ m => some (u, m) | _ => none
  msg_hash := nofun
  msg_key _ := rfl
  msg_sign _ _ := rfl

variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R] [Fintype Val] [Inhabited R]
  [Nonempty Seed] [Nonempty K] [Nonempty U] [Nonempty M] [Nonempty Out] [Nonempty P]

/-- A program whose coins are fixed as a forger of the note, for `s` signatures. -/
def forger (σ₀ : P × R × π.Body) (s : ℕ) (d : Dice (MarkingChances.Qry (π.ty U Seed K P O M R Unit)) (fun _ => GAns π Seed P R) ((U × M) × Option (P × R × π.Body))) : Par.Forger π U Seed K P O M R (∀ q, Void q) :=
  let τ := tree σ₀ (fun o : (U × M) × _ => (o.1.1, o.1.2, o.2)) d
  have : Nonempty π.Body := ⟨σ₀.2.2⟩
  ⟨fun _ => calls.next τ, fun _ => τ.out, Fintype.card U + s⟩

variable {F : Fns π Seed K P O M R} {μ : PMF O} {Z} (hZ : (functions F U).Computes μ Z) (σ₀) (B : Forger Empty Void (U × M) _ _) {s}
  (hs : ∀ pk, (B pk).Cost signs s)
include hZ hs

/-- The note's game contains EUF-CMA; `s` signing queries in all meet the cap `s` for each key. -/
theorem contains : ∃ d, FixesOne (calls.asks μ B) d ∧ MainStatements.Capped (forger (K := K) (O := O) σ₀ s d) s ∧
    (chance (Z.euf B)).toReal ≤ pr (F.Wins (forger σ₀ s d)) := by
  have : Nonempty π.Body := ⟨σ₀.2.2⟩
  obtain ⟨d, hd, few, le⟩ := fixed (C := calls (K := K)) hZ (g := F.game) (fun _ _ => ⟨nofun, fun _ => rfl, fun _ _ => rfl⟩) σ₀ (fun o => (o.1.1, o.1.2, o.2)) B hs
  exact ⟨d, hd, fun _ f u => few f _ (fun x : O × M => .sign u x.1 x.2) (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) fun _ => rfl,
    le (fun t x θ => π.Vf F.Hc F.H8 (F.vk (t x.1)) x.2.1 x.2.2 ∧ ¬ asked θ (.corrupt x.1) ∧ ∀ o, ¬ asked θ (.sign x.1 o x.2.1))
      fun _ _ _ _ ok fresh made => ⟨ok, fun ⟨_, h⟩ => (by rcases made _ h with ⟨x, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> first | exact x.elim | cases h),
        fun _ ⟨_, h⟩ => fresh (List.mem_filterMap.2 ⟨_, h, rfl⟩)⟩⟩

/-- Theorem A: the reductions run the forger with its coins and options fixed, and keep the rules of their games. -/
theorem bound (W : π.Wide) (z : Γ) : ∃ d, FixesOne (calls.asks μ B) d ∧ let Y := setup W F (forger σ₀ s d) z
    (chance (Z.euf B)).toReal ≤ MarkingChances.cr Y.Htop Y.redCr + ∑ u, Y.terms u (π.skip W z) ∧ Y.Rules (π.skip W z) s := by
  obtain ⟨d, hd, few, le⟩ := contains hZ σ₀ B hs
  exact ⟨d, hd, le.trans (MainStatements.forgery_bound_case W F _ z few).1, (MainStatements.forgery_bound_case W F _ z few).2⟩

end Fixed

namespace Compressing
variable {Γ Val Out Y U Seed K P O M R Raw : Type} {π : Par Γ Val Out Y} [Inhabited Γ] [Inhabited Val]

/-- The scheme with compressing chains; the verifier also checks the widths of the words. -/
def functions (F : FnsC π Seed K P O M R) (U : Type) : Functions Void (U → Seed) U (Out × P) O (U × M) (P × R × π.Body) where
  pub _ t u := (F.vk (t u), (F.B11 (t u)).2.2)
  sign _ t o m := F.sign (t m.1) o m.2
  ok _ pk m σ := π.Vf F.Hc F.H8 (pk m.1).1 m.2 σ ∧ F.parses (pk m.1).1 m.2 σ

def calls [Nonempty (Out × P)] : Calls Void U (Out × P) O (U × M) (P × R × π.Body) (MarkingChances.Qry (π.ty U Seed K P O M R Unit)) (GAnsC π Seed P R) where
  hash := nofun
  value := nofun
  key u := .pub u
  pub | .key vk p => (vk, p) | _ => Classical.arbitrary _
  sign o m := .sign m.1 o m.2
  sig | .sig σ => σ | _ => none
  msg | .sign u _ m => some (u, m) | _ => none
  msg_hash := nofun
  msg_key _ := rfl
  msg_sign _ _ := rfl

variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R] [Fintype Val] [Inhabited R]
  [Nonempty Seed] [Nonempty K] [Nonempty U] [Nonempty M] [Nonempty Out] [Nonempty P] [Fintype Raw] [Nonempty Raw]

/-- A program whose coins are fixed as a forger of the note, for `s` signatures. -/
def forger (σ₀ : P × R × π.Body) (s : ℕ) (d : Dice (MarkingChances.Qry (π.ty U Seed K P O M R Unit)) (fun _ => GAnsC π Seed P R) ((U × M) × Option (P × R × π.Body))) :
    ForgerC π U Seed K P O M R (∀ q, Void q) :=
  let τ := tree σ₀ (fun o : (U × M) × _ => (o.1.1, o.1.2, o.2)) d
  have : Nonempty π.Body := ⟨σ₀.2.2⟩
  ⟨fun _ => calls.next τ, fun _ => τ.out, Fintype.card U + s⟩

/-- Theorem C: its terms are those of the forger with its coins and options fixed. -/
theorem bound {F : FnsC π Seed K P O M R} {μ : PMF O} {Z} (hZ : (functions F U).Computes μ Z) (σ₀) (B : Forger Empty Void (U × M) _ _) {s}
    (hs : ∀ pk, (B pk).Cost signs s) (W : π.WideC) (z : Γ) (wd : ℕ → Raw → Val) (B9r : K → π.SecF → Raw)
    (hf : ∀ j x y, pr (fun r => wd j r = wd j x) = pr fun r => wd j r = wd j y) (hB : ∀ A : ForgerC π U Seed K P O M R (∀ q, Void q), ∀ k,
      F.B9 k = fun s => (setupC W F A z).msE wd s (B9r k s)) : ∃ d, FixesOne (calls.asks μ B) d ∧ let X := setupC W F (forger σ₀ s d) z
    (chance (Z.euf B)).toReal ≤ MarkingChances.cr X.Htop X.redCr + 3 * pr X.HitT + ∑ u, X.termsE wd (skipC W z) B9r u := by
  have : Nonempty π.Body := ⟨σ₀.2.2⟩
  obtain ⟨d, hd, -, le⟩ := fixed (C := calls (K := K)) hZ (g := F.game) (fun _ _ => ⟨nofun, fun _ => rfl, fun _ _ => rfl⟩) σ₀ (fun o => (o.1.1, o.1.2, o.2)) B hs
  exact ⟨d, hd, (le (fun t x θ => (π.Vf F.Hc F.H8 (F.vk (t x.1)) x.2.1 x.2.2 ∧ F.parses (F.vk (t x.1)) x.2.1 x.2.2) ∧
      ¬ asked θ (.corrupt x.1) ∧ ∀ o, ¬ asked θ (.sign x.1 o x.2.1))
    fun _ _ _ _ ok fresh made => ⟨ok, fun ⟨_, h⟩ => (by rcases made _ h with ⟨x, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> first | exact x.elim | cases h),
      fun _ ⟨_, h⟩ => fresh (List.mem_filterMap.2 ⟨_, h, rfl⟩)⟩).trans (MainStatements.win_bound W F (forger σ₀ s d) z wd B9r hf (hB _))⟩

end Compressing

namespace Ledger
open WordVerifier TowerField Leaf CompiledCircuits ChainSigSet
variable (c : Cf) (id : Dg) (path : K) {U : Type}

/-- The ledger's signer on words, for the keys `U`. -/
def functions (U : Type) : Functions Void (U → Dg) U (Dg × Dg) K (U × Dg) (Sig K) where
  pub _ t u := (keyOf c (set id) (t u) path, (sub c (set id) (t u) path 1).1)
  sign _ t o m := signOf c (set id) m.2 (t m.1) path o
  ok _ pk m σ := verify c (set id) (pk m.1).1 m.2 σ = true

/-- Signatures verify. -/
theorem verifies (f t o m σ) (h : (functions c id path U).sign f t o m = some σ) :
    (functions c id path U).ok f ((functions c id path U).pub f t) m σ := by
  dsimp only [functions] at h ⊢
  rw [signOf_eq] at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [verify_up, keyOf_eq]
  exact MainStatements.correct par _ _ _ _ _ _ _ hx

def calls : Calls Void U (Dg × Dg) K (U × Dg) (Sig K) (Qry U) Ans where
  hash := nofun
  value := nofun
  key u := .pub u
  pub | .key vk p => (vk, p) | _ => Classical.arbitrary _
  sign o m := .sign m.1 o m.2
  sig | .sig σ => σ | _ => none
  msg | .sign u _ m => some (u, m) | _ => none
  msg_hash := nofun
  msg_key _ := rfl
  msg_sign _ _ := rfl

variable [Fintype U] [Nonempty U]

/-- A program whose coins are fixed as a forger of the note, for `s` signatures. -/
def forger (σ₀ : Sig K) (s : ℕ) (d : Dice (Qry U) (fun _ => Ans) ((U × Dg) × Option (Sig K))) : WordVerifier.Forger U (∀ q, Void q) :=
  let τ := tree σ₀ (fun o : (U × Dg) × _ => (o.1.1, o.1.2, o.2)) d
  have : Nonempty (Sig K) := ⟨σ₀⟩
  ⟨fun _ => calls.next τ, fun _ => τ.out, Fintype.card U + s⟩

/-- Theorem A for the ledger's signer, for every compression function `c`. -/
theorem bound {μ : PMF K} {Z} (hZ : (functions c id path U).Computes μ Z) (σ₀) (B : Forger Empty Void (U × Dg) _ _) {s}
    (hs : ∀ pk, (B pk).Cost signs s) : ∃ d, FixesOne (calls.asks μ B) d ∧ let X := setup wide (fns c id path) (forger σ₀ s d).gen 0
    (chance (Z.euf B)).toReal ≤ MarkingChances.cr X.Htop X.redCr + ∑ u, X.terms u (par.skip wide 0) ∧ X.Rules (par.skip wide 0) s := by
  have : Nonempty (Sig K) := ⟨σ₀⟩
  obtain ⟨d, hd, few, le⟩ := fixed (C := calls) hZ (g := game c id path) (fun _ _ => ⟨nofun, fun _ => rfl, fun _ _ => rfl⟩) σ₀ (fun o => (o.1.1, o.1.2, o.2)) B hs
  have main := MainStatements.forgery_bound_ledger c id path (forger σ₀ s d) (Q := s) fun x f u => by
    have := few (fun y => upA (f y)) _ (fun x : K × Dg => .sign u x.1 x.2) (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) fun _ => rfl
    beta_reduce at this
    rw [HashSigs.run_map upA _ (fun _ => f) _ _ fun _ _ => rfl] at this
    simp only [asked_map] at this; exact this
  exact ⟨d, hd, (le (fun t x θ => verify c (set id) (keyOf c (set id) (t x.1) path) x.2.1 x.2.2 = true ∧
      ¬ asked θ (.corrupt x.1) ∧ ∀ o, ¬ asked θ (.sign x.1 o x.2.1))
    fun _ _ _ _ ok fresh made => ⟨ok, fun ⟨_, h⟩ => (by rcases made _ h with ⟨x, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> first | exact x.elim | cases h),
      fun _ ⟨_, h⟩ => fresh (List.mem_filterMap.2 ⟨_, h, rfl⟩)⟩).trans main.1, main.2⟩

end Ledger
end Games.N000012
