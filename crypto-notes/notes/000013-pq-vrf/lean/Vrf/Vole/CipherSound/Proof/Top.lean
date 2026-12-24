import Vrf.Vole.CipherSound.Proof.Parts
import Vrf.Select.Main
/-! # Theorem B, where the hashes cover a name -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype Equiv Function
open Quantum (Tabled)
open scoped ENNReal
variable {Q Z' G X α β : Type} {R : Q → Type} {V' : Z' → Type} {RG : G → Type} {RX : X → Type} {P : Params} {b : Bool}

theorem passes_eq (ν : (z : Z') → PMF (V' z)) (E : Env G RG) (r : (c : Q) → Prog Z' V' (R c)) (p : Prog (Q ⊕ G) (Two R RG) α)
    (T : α → Prog Q R β) (test : β → Prop) : passes ν E ((p >>= fun x => Core.left (T x)).via (lift r)) test =
    mean ((Core.beside (.random ν) E).law ((p >>= fun x => Core.left (test <$> T x)).via (lift r))) ind := by
  rw [passes, mean_ind_true, ← Select.via_map, _root_.map_bind]; simp only [left_map]
theorem accepts_plain {Z Salt F : Type} {V : Z → Type} {C : Vole.Chain P.R V Salt F} (a : ∀ s σ f m, NoDraw (C.first s σ f m))
    (b : ∀ h, NoDraw (C.one h)) (c : ∀ h x y m, NoDraw (C.second h x y m)) (d : ∀ h, NoDraw (C.chi h))
    (e : ∀ h x y, NoDraw (C.third h x y)) (l : ∀ h i, NoDraw (C.last h i)) (s σ f q π) : NoDraw (C.accepts s σ f q π) :=
  noDraw_bind (noDraw_bind (a ..) fun _ => noDraw_bind (b _) fun ⟨_, _⟩ => noDraw_bind (c ..) fun _ =>
    noDraw_bind (noDraw_pure _) fun ⟨_, _⟩ => noDraw_bind (d _) fun _ => e ..) fun _ => noDraw_bind (l ..) fun _ => noDraw_pure _
attribute [local irreducible] Vole.all num low aes256 in
theorem verify_plain {A : Split P RX} (ok : A.Ok) (y : P.St × Proof (A.opsB b)) : NoDraw (A.verifyB y) := by
  have h (z : Pt P) : NoDraw (hash z) := (hash_reads z).noDraw
  have a (k x) : NoDraw (aes256 (P := P) k x) := (aes_reads k x).noDraw
  have v : NoDraw ((A.opsB b).verify y.1 y.2) := by
    refine noDraw_bind (h _) fun σ => noDraw_bind (recover_reads σ (plainProof A y.2)).noDraw fun o => ?_
    rcases o with _ | ⟨f, q⟩
    · trivial
    refine accepts_plain (fun _ _ _ _ => ?_) (fun _ => ?_) (fun _ _ _ _ => h _) (fun _ => ?_) (fun _ _ _ => ?_) (fun _ _ => ?_) _ _ _ _ _
    · exact noDraw_bind (noDraw_all fun _ => h _) fun _ => h _
    · simp only [opsB, chainB, chain]; exact noDraw_map _ (noDraw_all fun _ => a _ _)
    · cases b
      exacts [noDraw_all (ι := Fin P.nh) fun _ => noDraw_map _ (a _ _), trivial]
    · cases b
      exacts [h _, trivial]
    · simp only [opsB, chainB, chain]; exact noDraw_bind (a _ _) fun _ => noDraw_ite (noDraw_map _ (h _)) trivial
  exact noDraw_bind (noDraw_via (fun _ _ => trivial) v) fun _ => noDraw_bind (ok.plain _) fun _ => trivial
theorem fix_plain (ω) (c : Z P ⊕ X) : NoDraw (fix (RX := RX) ω c) := by
  rcases c with (z | z | z) | z <;> first | trivial | exact fun _ => trivial
set_option exponentiation.threshold 1100 in
theorem small : ENNReal.ofReal (Real.exp (-2 ^ 63)) + .ofReal (Real.exp (-2 ^ 63)) + .ofReal (Real.exp (-2 ^ 22)) ≤
    .ofReal (1 / 2 ^ 1000) := by
  have one {x : ℝ} (h : 1002 ≤ x) : Real.exp (-x) ≤ 1 / 2 ^ 1002 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) (le_trans ?_ (Real.exp_le_exp.2 h))
    rw [show (1002 : ℝ) = (1002 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have a := one (x := 2 ^ 63) (by norm_num); have b := one (x := 2 ^ 22) (by norm_num)
  have : (1 : ℝ) / 2 ^ 1000 = 4 * (1 / 2 ^ 1002) := by rw [show 1002 = 1000 + 2 from rfl, pow_add]; field_simp; norm_num
  have : (0 : ℝ) ≤ 1 / 2 ^ 1002 := by positivity
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem named_core (A : Split P RX) [∀ x, Fintype (RX x)] (ρ : (x : X) → PMF (RX x)) (E : Env G RG) {n γ : ℝ}
    {who : {Z G α : Type} → {V : Z → Type} → {RG : G → Type} → (G → Bool) → (Z → Bool) → Prog (Z ⊕ G) (Two V RG) α → Prop}
    {bound : (ε M : ℝ) → ℕ → ℝ} (H : OnChains False who bound) {s : G → Bool} (tab : Tabled E s) (p : Prog _ _ (P.St × Proof (A.opsB b))) (ok : P.Sound) (fl : Flat P b) (okA : A.Ok)
    (few : Aes.Holds P.G (2 ^ P.c) n γ) {ε : ℝ} (D : P.R.Doom ε) {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ x, 0 ≤ x → bound x 1 0 ≤ c * x)
    (b0 : 0 ≤ bound (err P n) (2 ^ 256) 12)
    (w₀ : ∀ ω, who s Sum.isLeft ((p >>= fun y => Core.left (saltCall A y)).via (lift (fix ω))))
    (w₁ : ∀ e a π, who s (counted ∘ cellB) ((p >>= fun y => Core.left (traceB A a n D y)).via (lift (rt e a π)))) :
    A.cheatsB D ρ E p ≤ c * γ + bound (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000 := by
  have use := Aes.inUse P n γ ok.toOk few
  have γ0 : 0 ≤ γ := le_trans ENNReal.toReal_nonneg (use 0)
  obtain ⟨e, he⟩ := exists_split
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have e₀ : (p >>= fun y => Core.left (A.verifyB y) >>= fun ok => pure (ok = true ∧ D.False y.1 () ())) =
      p >>= fun y => Core.left (R' := RG) ((fun ok => ok = true ∧ D.False y.1 () ()) <$> A.verifyB y) := by
    simp only [left_map]; rfl
  rw [← mean_ind_true, e₀, world_mean, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (mean_mono _ fun a _ => (mean_mono _ fun b _ => ?_).trans (mean_add _
    (fun b => passes (law₁ P ρ) E ((p >>= fun y => Core.left (saltCall A y)).via (lift (fix (a, b)))) fun y => BadSalt P n (a, b) y.2)
    fun b => mean ((Core.beside (.random (law₁ P ρ)) E).law ((p >>= fun y =>
      Core.left ((·.isSome = true) <$> traceB A a n D y)).via (lift (fix (a, b))))) ind).le) ((mean_add ..).trans_le (add_le_add ?_ ?_))
  · rw [passes_eq, then_lift, then_lift, then_lift]
    refine split_le _ E _ (fun y => noDraw_via (fix_plain _) (noDraw_map _ (verify_plain okA y)))
      (fun y => noDraw_via (fix_plain _) fun _ => trivial)
      (fun y => noDraw_via (fix_plain _) (noDraw_map _ (trace_reads A a n D okA y).noDraw)) fun g y h => ?_
    simp only [val_via, val_map] at h ⊢
    refine (trace_some (a := a) (n := n) (fun _ => rfl) h.1 h.2).imp_left fun ⟨f, l⟩ => ⟨fun z => g (.inl z), f, ?_⟩
    rwa [show (fun z => val g (fix (a, b) (.inl z))) = Aes.tables P (fun z => g (.inl z)) (a, b) from
      funext fun z => by rcases z with z | z | z <;> rfl] at l
  · rw [← mean_unif_prod fun ω : Ciphers => passes (law₁ P ρ) E ((p >>= fun y => Core.left (saltCall A y)).via (lift (fix ω)))
      fun y => BadSalt P n ω y.2, ENNReal.ofReal_mul c0]
    refine le_trans (mean_mono _ fun ω _ => (salt_le A ρ E n H tab p ω (w₀ ω)).trans ?_) ((mean_mul _ (.ofReal c)
      fun ω => mean (unif Dg) fun σ => ind (BadSalt P n ω σ)).trans_le (mul_le_mul_right ?_ _))
    · rw [add_zero]
      refine (ENNReal.ofReal_le_ofReal (hc _ ENNReal.toReal_nonneg)).trans_eq ?_
      rw [ENNReal.ofReal_mul c0, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
    · rw [mean_comm]; exact mean_le _ fun σ _ => inst_le (le_of_mass (use σ))
  · refine mean_le _ fun a _ => ?_
    rw [shift_mean e, ENNReal.ofReal_add b0 (by positivity)]
    refine le_trans (mean_le_add_bad _ (B := Dense (passing P e) ((1 + 1 / 2 ^ 20) * (P.thr / 2 ^ 64)))
      (g' := fun π => .ofReal (bound (err P n) (2 ^ 256) 12) + mean (unif (Dg × Ctr → RestB)) fun F => ind (¬ GoodB P a n (cph e π F)))
      (fun _ => mean_le_one _ ind_le_one) fun π _ hπ => ?_) ?_
    · rw [← passes_eq]
      refine (chain_le A ρ E n H tab p pairShare ok fl okA D he a π hπ (w₁ e a π)).trans_eq ?_
      rw [ENNReal.ofReal_add b0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
    · rw [mean_add, Common.mean_const, cph_mean e fun c => ind (¬ GoodB P a n c), add_assoc]
      exact add_le_add_right ((add_le_add (good_mass ok a n) (dense_mass grindShare ok.thr e)).trans small) _

theorem fix_reads (ω) (c : Z P ⊕ X) : Reads Qrom.all Sum.isLeft (fix (RX := RX) ω c) (if c.isLeft then 1 else 0) := by
  rcases c with (z | z | z) | z <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
theorem rt_reads (e a π) {o : Z P ⊕ X → Bool} (ho : ∀ c, paid₀ c → o c) (c : Z P ⊕ X) :
    Reads Qrom.all (counted ∘ cellB) (rt (RX := RX) e a π c) (if o c then 1 else 0) := by
  rcases c with (z | z | ⟨k, _ | _, x⟩) | z
  · rw [if_pos (ho _ rfl)]; exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩
  · trivial
  · rw [if_pos (ho _ rfl)]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · rw [if_pos (ho _ rfl)]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩
theorem paid_left (c : Z P ⊕ X) (h : paid₀ c) : c.isLeft := by cases c <;> first | rfl | exact h
theorem tabled_none (E : Env G RG) : Tabled E fun _ => false :=
  ⟨{ Ω := Unit, μ := .dirac (), part := fun _ => E, still := fun _ _ _ => nofun, mean := fun _ _ _ => by simp }⟩
set_option exponentiation.threshold 1100 in
theorem splitB (P : Params) (ε n γ : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type) [∀ x, Fintype (RX x)]
    (A : Split P RX) (ρ) (E : Env G RG) (p : Prog _ _ (P.St × Proof (A.opsB b))) (fl : Flat P b) (ok : P.Sound)
    (few : Aes.Holds P.G (2 ^ P.c) n γ) (okA : A.Ok) :
    (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
      A.cheatsB D ρ E p ≤ N * (err P n + γ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
    ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
      A.cheatsB D ρ E p ≤ W * γ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000 := by
  have nv1 : 1 ≤ nv P + A.n := by unfold nv; omega
  have salt (ω) (y : P.St × Proof (A.opsB b)) : Law.Calls Sum.isLeft ((saltCall A y).via (fix ω)) (nv P + A.n) := ⟨nv1, fun _ => trivial⟩
  have tr (e a π) (y : P.St × Proof (A.opsB b)) : Law.Calls (counted ∘ cellB) ((traceB A a n D y).via (rt e a π)) (nv P + A.n) :=
    calls_via (rt_reads e a π fun _ => id) (trace_reads A a n D okA y).calls
  have e0 : 0 ≤ err P n := le_trans (by positivity) err_ge
  refine ⟨fun h c => ?_, fun s q d h tab c => ?_⟩
  · intro N
    refine (named_core A ρ E (digestsClassical (h + (nv P + A.n)) False) (tabled_none E) p ok fl okA few D (c := N) (by positivity)
      (fun x x0 => ?_) (by positivity) (fun ω => ?_) fun e a π => ?_).trans (le_of_eq ?_)
    · simp only [if_false, Nat.cast_zero, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (by simp only [N]; push_cast; linarith) x0
    · rw [then_lift]; exact lawCalls_bind (calls_lift (fix_reads ω) c) fun y => calls_left (salt ω y)
    · rw [then_lift]; exact lawCalls_bind (calls_lift (rt_reads e a π paid_left) c) fun y => calls_left (tr e a π y)
    · simp only [if_false, N]; push_cast; ring
  · intro W
    have W0 : 0 ≤ W := sq_nonneg _
    have eW : Core.work q d ((h + (nv P + A.n) : ℕ) + 1) = W := by simp only [W]; push_cast; rw [add_assoc (h : ℝ) (nv P)]
    refine (named_core A ρ E (digestsShared q d (h + (nv P + A.n))) tab p ok fl okA few D (c := W) W0
      (fun x x0 => ?_) (by rw [eW]; unfold sharedBound; positivity) (fun ω => ?_) fun e a π => ?_).trans (le_of_eq (by rw [eW]))
    · rw [eW]; simp [sharedBound, Real.sq_sqrt x0]
    · rw [then_lift]; exact Counted.bind (player_lift (fix_reads ω) c) fun y => calls_left (salt ω y)
    · rw [then_lift]; exact Counted.bind (player_lift (rt_reads e a π paid_left) c) fun y => calls_left (tr e a π y)
theorem soundSplit : SoundSplit := fun P ε n γ D X G RX RG _ A ρ E p => splitB (b := false) P ε n γ D X G RX RG A ρ E p nofun
/-- The salt covers the whole name. -/
abbrev Names.split (A : Names P RX) : Split P RX := ⟨A, id, fun s _ => s⟩
theorem soundB (P : Params) (ε n γ : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type) [∀ x, Fintype (RX x)]
    (A : Names P RX) (ρ) (E : Env G RG) (p : Prog _ _ (P.St × Proof (A.opsB b))) (fl : Flat P b) (ok : P.Sound)
    (few : Aes.Holds P.G (2 ^ P.c) n γ) (okA : A.Ok) :
    (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
      A.cheatsB D ρ E p ≤ N * (err P n + γ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
    ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
      A.cheatsB D ρ E p ≤ W * γ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000 :=
  splitB P ε n γ D X G RX RG A.split ρ E p fl ok few ⟨okA, fun _ => rfl⟩
theorem soundNamed : SoundNamed := fun P ε n γ D X G RX RG _ A ρ E p => soundB (b := false) P ε n γ D X G RX RG A ρ E p nofun
theorem soundTwoNamed : SoundTwoNamed := fun P ε n γ D X G RX RG _ A ρ E p a b =>
  soundB (b := true) P ε n γ D X G RX RG A ρ E p fun _ => ⟨a, b⟩
end Vrf.Vole.Cipher
