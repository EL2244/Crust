import Vrf.Vole.Proof.CompleteHashed
import Vrf.Vole.Proof.PermProduct
/-! # Completeness of the form with AES trees -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Gadget Finset
open scoped ENNReal
variable {P : Params}

theorem noDraw_hash (z : Pt P) : NoDraw (hash z) := noDraw_call (V := V P) (.inl z)
theorem noDraw_aes256 (k x) : NoDraw (aes256 (P := P) k x) := noDraw_call (V := V P) (.inr (.inr _))
theorem noDraw_under (σ a x) : NoDraw (under (P := P) σ a x) :=
  noDraw_bind (noDraw_aes256 _ _) fun _ => noDraw_call (V := V P) (.inr (.inl _))
theorem chain_plain : (chain P).Plain where
  first _ _ _ _ := by simp only [chain]; with_reducible exact noDraw_bind (noDraw_all fun _ => noDraw_hash _) fun _ => noDraw_hash _
  one _ := by simp only [chain]; with_reducible exact noDraw_map _ (noDraw_all fun _ => noDraw_aes256 _ _)
  second _ _ _ _ := noDraw_hash _
  ask _ _ := trivial
  next _ _ _ := trivial
  chi _ := by simp only [chain]; exact noDraw_all (ι := Fin P.nh) fun _ => noDraw_map _ (noDraw_aes256 _ _)
  third _ _ _ := noDraw_hash _
  last _ _ := by simp only [chain]; with_reducible exact noDraw_bind (noDraw_aes256 _ _) fun _ => noDraw_ite (noDraw_map _ (noDraw_hash _)) (noDraw_pure _)
theorem noDraw_leaf (σ i j s) : NoDraw (leaf P σ i j s) := by
  unfold leaf
  exact noDraw_bind (noDraw_under _ _ _) fun _ => noDraw_bind (noDraw_all fun _ => noDraw_under _ _ _) fun _ => noDraw_pure _
theorem ops_plain : (ops P).Plain where
  chain := chain_plain
  salt _ _ := noDraw_hash _
  leaf := noDraw_leaf
  hash _ _ _ _ := by
    simp only [ops]
    exact noDraw_bind (noDraw_under _ _ _) fun _ => noDraw_bind (noDraw_under _ _ _) fun _ => noDraw_pure _
theorem ops_correct : (ops P).T.Correct fun _ => True :=
  leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => noDraw_map _ (noDraw_under _ _ _)

abbrev ν (z : Pt P) : PMF z.Ans := unif z.Ans
variable (P) in
def tabled : Tabled (ideal P) where
  Ext g s := Extends (fun z => g (.inl z)) s.1 ∧ (∀ x, g (.inr (.inl x)) = Core.both (s.2.1 x.1) x.2) ∧
    ∀ x, g (.inr (.inr x)) = Core.both (s.2.2 x.1) x.2
  step z s g r hr e := by
    rcases z with z | z | z
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨⟨(ro_keeps ν hy e.1).1, e.2⟩, (ro_keeps ν hy e.1).2⟩
    · obtain rfl : r = (Core.both (s.2.1 z.1) z.2, s) := by
        simp only [ideal, Core.beside, Core.idealCipher, Core.table, PMF.pure_map, PMF.support_pure] at hr; exact hr
      exact ⟨e, e.2.1 z⟩
    · obtain rfl : r = (Core.both (s.2.2 z.1) z.2, s) := by
        simp only [ideal, Core.beside, Core.idealCipher, Core.table, PMF.pure_map, PMF.support_pure] at hr; exact hr
      exact ⟨e, e.2.2 z⟩
  some s := by
    obtain ⟨g, e⟩ := exists_extends ν s.1
    exact ⟨fun | .inl z => g z | .inr (.inl x) => Core.both (s.2.1 x.1) x.2 | .inr (.inr x) => Core.both (s.2.2 x.1) x.2,
      e, fun _ => rfl, fun _ => rfl⟩
variable (P) in
/-- The counter i is not valid at h, where π is the permutation under h. -/
def miss (π : Equiv.Perm Blk) (h : Dg) (i : Fin (2 ^ 32)) : Prog (Pt P) Pt.Ans Prop :=
  if low (π (num i)) < P.thr then (· = 0) <$> call (R := Pt.Ans) (.delta h i) else pure True
variable (P) in
def Φ (l : List (Fin (2 ^ 32))) (h : Dg) (s : (ideal P).σ) : ℝ≥0∞ := odds ν (allOf (miss P (s.2.2 h) h) l) s.1
variable {l : List (Fin (2 ^ 32))}
theorem Φ_step (h z s) : mean ((ideal P).answer z s) (fun r => Φ P l h r.2) ≤ Φ P l h s := by
  rcases z with z | z | z
  · exact (mean_map _ _ _).le.trans (odds_step ν (allOf (miss P (s.2.2 h) h) l) z s.1).le
  · exact ((mean_map _ _ _).trans ((mean_map _ _ _).trans (mean_pure _ _))).le
  · exact ((mean_map _ _ _).trans ((mean_map _ _ _).trans (mean_pure _ _))).le
theorem Φ_one (h s) (st : ∀ g, (tabled P).Ext g s → (ops P).Stuck (fun _ => True) g h) : 1 ≤ Φ P l h s := by
  refine odds_one ν (noDraw_allOf (t := miss P _ h) (fun i => noDraw_ite (noDraw_map _ (noDraw_call _)) (noDraw_pure _)) _) fun g e =>
    (val_allOf ..).2 fun i _ => ?_
  have := st (fun | .inl z => g z | .inr (.inl x) => Core.both (s.2.1 x.1) x.2 | .inr (.inr x) => Core.both (s.2.2 x.1) x.2)
    ⟨e, fun _ => rfl, fun _ => rfl⟩ i
  simp only [ops, chain, aes256, hash, val_bind, val_call, val_ite, Core.both, if_true, val_map, val_pure] at this
  unfold Cipher.miss
  split
  · next c => simpa [c] using this
  · trivial

theorem num_injective : Function.Injective fun i : Fin (2 ^ 32) => num i := fun i j e => Fin.ext <| Nat.eq_of_testBit_eq fun b => by
  by_cases c : b < 128
  · have := congrFun e ⟨b, c⟩
    simp only [num] at this
    revert this; cases i.val.testBit b <;> cases j.val.testBit b <;> simp
  · have : ∀ k : Fin (2 ^ 32), k.val < 2 ^ b := fun k => k.2.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    rw [Nat.testBit_lt_two_pow (this i), Nat.testBit_lt_two_pow (this j)]
theorem card_passing {t : ℕ} (ht : t ≤ 2 ^ 64) : t * 2 ^ 64 ≤ Nat.card {y : Blk // low y < t} := by
  let f : Fin t × (Fin 64 → F2) → Blk := fun x => Fin.append (m := 64) (n := 64) (finFunctionFinEquiv.symm (x.1.castLE ht)) x.2
  have hf : Function.Injective f := fun x y e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((Fin.appendEquiv 64 64).injective (a₁ := (_, _)) (a₂ := (_, _)) e)
    exact Prod.ext (Fin.castLE_injective _ (finFunctionFinEquiv.symm.injective e1)) e2
  have lt : ∀ x, low (f x) < t := fun x => by
    have e : low (f x) = (finFunctionFinEquiv (finFunctionFinEquiv.symm (x.1.castLE ht)) : Fin (2 ^ 64)) := by
      rw [finFunctionFinEquiv_apply]
      exact sum_congr rfl fun b _ => congrArg (fun a : F2 => a.val * 2 ^ b.val) (Fin.append_left (m := 64) (n := 64) _ _ b)
    simp [e]
  have := Nat.card_le_card_of_injective (fun x => (⟨f x, lt x⟩ : {y : Blk // low y < t})) fun x y e => hf (congrArg Subtype.val e)
  simpa using this
theorem le_sum_all {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (i : ι) : f i ≤ ∑ j, f j := single_le_sum (fun _ _ => zero_le) (mem_univ i)
theorem mean_beside {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (E : Env Q R) (E' : Env Q' R') (φ : E.σ × E'.σ → ℝ≥0∞) :
    mean (Core.beside E E').start φ = mean E.start fun s => mean E'.start fun s' => φ (s, s') :=
  (mean_bind _ _ _).trans (mean_congr _ fun _ _ => mean_map _ _ _)
theorem Φ_start (hl : l.Nodup) (len : l.length = 2 ^ 32) (ht : P.thr ≤ 2 ^ 64) (h : Dg) : mean (ideal P).start (Φ P l h) ≤
    .ofReal ((1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32) := by
  have c1 : (1 : ℝ) ≤ Nat.card P.G.Chal := by exact_mod_cast Nat.card_pos
  have s1 : 1 / (Nat.card P.G.Chal : ℝ) ≤ 1 := (div_le_one (by positivity)).2 c1
  have one : ∀ π i, odds ν (miss P π h i) (fun _ => none) =
      if low (π (num i)) < P.thr then .ofReal (1 / Nat.card P.G.Chal) else 1 := fun π i => by
    unfold Cipher.miss
    split
    · rw [odds, mean_lawWith_map, lawWith_call, ro_none _ rfl, mean_map]
      exact (mean_unif_ind fun c : P.G.Chal => c = 0).trans (by simp)
    · simp [odds, lawWith]
  have all : ∀ π, odds ν (allOf (miss P π h) l) (fun _ => none) = ((l.map fun i : Fin (2 ^ 32) => num i.val).map
      fun x => if low (π x) < P.thr then ENNReal.ofReal (1 / Nat.card P.G.Chal) else 1).prod := fun π => by
    rw [odds_allOf ν (t := miss P π h) (fun | .delta _ i => some i | _ => none)
      (fun i => .ite (.map (.call_zero (by simp) _)) (.pure _ _)) hl, List.map_map]
    simp only [one, Function.comp_def]
  have := mean_cipher_prod h (low · < P.thr) (card_passing ht) (by positivity) s1 (hl.map num_injective)
  rw [List.length_map, len, show (Fintype.card Blk : ℝ) = 2 ^ 128 by simp; norm_num] at this
  refine (mean_beside _ _ _).le.trans ((mean_pure _ _).le.trans ((mean_beside _ _ _).le.trans (mean_le _ fun _ _ => ?_)))
  exact le_trans (mean_mono _ fun π _ => (all (π h)).le) this

variable (P) in
/-- The form with other steps for χ and the third digest. -/
abbrev opsWith (χ : Dg → Prog (Z P) (V P) (P.R.NH → P.G.K)) (th : Dg → (Fin P.dm → P.G.K) → P.G.K → Prog (Z P) (V P) Dg) :
    Ops P.R (Z P) (V P) := { ops P with C := { chain P with chi := χ, third := th } }
theorem incomplete_with {χ th} (pl : (opsWith P χ th).Plain) {St W K : Type} {U : Outer P.R St W K} (F once t) (hS : P.G.Exact)
    (hR : P.R.Graded (P.dm + 1)) (hU : U.Honest) (hK : U.Carries) {Q : Type} {RQ : Q → Type} (E : Env Q RQ)
    (B : Nizk.World RQ (V P) (St × W)) {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ h, mean (ideal P).start (Φ P l h) ≤ .ofReal c) :
    ((opsWith P χ th).system F U once t).incomplete (Core.beside E (ideal P)) B ≤ 2 ^ 256 * c := by
  let Ψ := fun s => ∑ h, Φ P l h s
  have sum : ∀ z s, mean ((ideal P).answer z s) (fun r => Ψ r.2) ≤ Ψ s := fun z s =>
    (mean_sum _ _ _).le.trans (sum_le_sum fun h _ => Φ_step h z s)
  have le : ∀ h s, Φ P l h s ≤ Ψ s := fun h s => 
    le_sum_all (fun h => Φ P l h s) h
  have start := (mean_sum univ (ideal P).start (Φ P l)).le.trans
    (sum_le_card_nsmul univ (fun h => mean (ideal P).start (Φ P l h)) _ fun h _ => hc h)
  change mean (ideal P).start Ψ ≤ _ at start
  clear_value Ψ
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_true]
  refine (mean_mono _ (g' := fun u => Ψ u.2) fun u _ => (Ops.incomplete_le (O := opsWith P χ th) ops_correct pl
    (accepted _ _ _ _ _ _ hS hR ops_correct pl) hU hK (tabled P) (Φ := Φ P l) Φ_step Φ_one F once t E B u).trans ?_).trans ?_
  · refine le_trans (mean_mono _ fun x _ => (mean_mono _ fun r _ => le _ _).trans (mean_lawWith_le_potential sum _ _))
      (mean_lawWith_le_potential (Ψ := fun u : E.σ × (ideal P).σ => Ψ u.2) (fun z u => ?_) B u)
    cases z with
    | inl z => exact (mean_map _ _ _).le.trans (mean_le _ fun _ _ => le_rfl)
    | inr z => exact (mean_map _ _ _).le.trans (sum z u.2)
  · refine (mean_beside _ _ _).le.trans (mean_le _ fun _ _ => start.trans_eq ?_)
    have : (univ : Finset Dg).card = 2 ^ 256 := by rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [ENNReal.ofReal_mul (by positivity), nsmul_eq_mul, this, ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
theorem incomplete_le {St W K : Type} {U : Outer P.R St W K} (F once t) (hS : P.G.Exact) (hR : P.R.Graded (P.dm + 1)) (hU : U.Honest)
    (hK : U.Carries) {Q : Type} {RQ : Q → Type} (E : Env Q RQ) (B : Nizk.World RQ (V P) (St × W)) {c : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ h, mean (ideal P).start (Φ P l h) ≤ .ofReal c) :
    ((ops P).system F U once t).incomplete (Core.beside E (ideal P)) B ≤ 2 ^ 256 * c :=
  incomplete_with (χ := (chain P).chi) (th := (chain P).third) ops_plain F once t hS hR hU hK E B c0 hc
theorem _root_.Vrf.Vole.cipherComplete : CipherComplete := fun _ _ _ _ _ F once t hS hR hU hK ht _ _ E B =>
  incomplete_le F once t hS hR hU hK E B (Even.pow_nonneg ⟨2 ^ 31, by norm_num⟩ _)
    (Φ_start (List.nodup_finRange _) List.length_finRange ht)
end Vrf.Vole.Cipher
