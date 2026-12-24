import Reproof.ProtocolClaim
import Reproof.UniversalKeys
/-! What each value reads, and solving for masks. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Protocol
open Law Pad

section shifts
variable {Ω A B : Type} [Finite Ω] [AddCommGroup Ω] [Finite B] [Nonempty B] [Finite A] [Nonempty A]
/-- ψ is uniform given φ if shifts that keep φ make ψ uniform -/
theorem pair_unif {G : Type} (ν : Law G) (ι : G → Ω) {φ : Ω → A} {ψ : Ω → B}
    (ha : ∀ x σ, φ (x + ι σ) = φ x) (hb : ∀ x, ν.map (fun σ => ψ (x + ι σ)) = unif B)
    (h0 : (unif Ω).map φ = unif A) : (unif Ω).map (fun x => (φ x, ψ x)) = unif (A × B) := by
  refine ext_E fun f => ?_
  rw [E_unif_prod, ← h0]
  simp only [E_map]
  calc _ = ν.E fun σ => (unif Ω).E fun x => f (φ (x + ι σ), ψ (x + ι σ)) := by
        rw [← ν.E_const ((unif Ω).E _)]
        exact ν.E_congr fun σ => (E_unif_add' (ι σ) fun x => f (φ x, ψ x)).symm
    _ = _ := by
        rw [E_comm]
        refine E_congr _ fun x => ?_
        rw [← hb x]; simp only [E_map, ha]

theorem pair_shift [AddCommGroup B] {φ : Ω → A} {ψ : Ω → B}
    (h : ∀ τ, ∃ σ, ∀ x, φ (x + σ) = φ x ∧ ψ (x + σ) = ψ x + τ) (h0 : (unif Ω).map φ = unif A) :
    (unif Ω).map (fun x => (φ x, ψ x)) = unif (A × B) := by
  choose ι h using h
  refine pair_unif (unif B) ι (fun x σ => (h σ x).1) (fun x => ext_E fun f => ?_) h0
  simp only [E_map, (h _ x).2, E_unif_add]

theorem unif_shift [AddCommGroup B] (ψ : Ω → B) (h : ∀ τ, ∃ σ, ∀ x, ψ (x + σ) = ψ x + τ) :
    (unif Ω).map ψ = unif B := eq_unif_of_inv _ fun τ f => by
  obtain ⟨σ, e⟩ := h τ
  simp only [E_map, ← e]
  exact E_unif_add' σ fun x => f (ψ x)

theorem unif_bij {g : A → B} (h : Function.Bijective g) : (unif A).map g = unif B :=
  ext_E fun f => by rw [E_map]; exact E_unif_equiv (Equiv.ofBijective g h) f
end shifts

namespace Setup
variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F J) (P : Constraints F)
local notation "ι" => algebraMap K F
local notation "β₂" => ZMod.castHom (dvd_refl 2) F
variable (c : ℕ → S.Ch) {W W₂ : ℕ → ℕ → K}

section plain
omit [CharP F 2]
theorem put_add (Z Y : Fin S.nr → Fin 256 → K) (W : ℕ → ℕ → K) : S.put (Z + Y) W = S.put Z W + S.put Y 0 := by
  funext q p
  simp only [put, Pi.add_apply, nat_add, Pi.zero_apply]
  split_ifs <;> simp
theorem put0 (Y : Fin S.nr → Fin 256 → K) (q p : ℕ) : S.put Y 0 q p = nat (nat Y q) p := by
  unfold put
  split_ifs with h
  · rfl
  · exact (nat_ge _ (by omega)).symm
def zn (g : ℕ → ℕ → K) : Fin S.nr → Fin 256 → K := fun q p => g q p
theorem nat_zn (g : ℕ → ℕ → K) (q p : ℕ) :
    nat (nat (S.zn g) q) p = if q < S.nr ∧ p < 256 then g q p else 0 := by
  unfold nat zn
  by_cases a : q < S.nr <;> by_cases b : p < 256 <;> simp [a, b]

theorem ip_congr (h : ∀ q p, 256 ≤ p → W q p = W₂ q p) {Ω : ℕ → ℕ → F} (hΩ : ∀ q p, p < 256 → Ω q p = 0) :
    S.ip W Ω = S.ip W₂ Ω := S.tot_congr fun q p => by
  by_cases hp : p < 256
  · simp only [hΩ q p hp, mul_zero]
  · rw [h q p (by omega)]
theorem ent_congr (h : ∀ q p, 256 ≤ p → W q p = W₂ q p) : S.ent P W = S.ent P W₂ := by
  funext κ l v; exact S.ip_congr h (P.form_off κ l v)
theorem z_congr (h : ∀ q p, 256 ≤ p → W q p = W₂ q p) : S.z W = S.z W₂ := by
  funext b y
  unfold z
  split_ifs with hu
  · rfl
  · rw [h _ _ (by omega)]

theorem valid_put {x} (h : S.Valid P x W) (Z) : S.Valid P x (S.put Z W) := by
  have e : ∀ q p, 256 ≤ p → S.put Z W q p = W q p := fun q p hp => if_neg (by omega)
  refine ⟨h.one, fun q p hq => ?_, ?_, ?_, ?_, fun l hl v hv => ?_, fun j => (e _ _ (S.pub_rng j).2.1).trans (h.pub j)⟩
  · unfold put
    split_ifs with hu
    · rw [nat_ge Z (by have := S.cube.1; omega), nat_zero]
    · exact h.zero q p hq
  · rw [S.z_congr e]; exact h.bit
  · rw [S.ent_congr P e]; exact h.mul
  · rw [S.ent_congr P e]; exact h.dot
  · rw [S.ip_congr e (P.lin_off l v)]; exact h.lin l hl v hv

theorem fW_add (W D : ℕ → ℕ → K) (p : ℕ) : S.fW (W + D) c p = S.fW W c p + S.fW D c p := by
  simp only [fW, Pi.add_apply, map_add, ext_plus]
theorem fW_nil {D : ℕ → ℕ → K} {p : ℕ} (h : ∀ q, D q p = 0) : S.fW D c p = 0 := by
  simp only [fW, h, map_zero, ext_nil]
theorem scl_ne (h : S.lam₁ c ≠ 0) (κ : S.Pd) : S.scl c κ ≠ 0 := by cases κ <;> simp [scl, h]
end plain

theorem bsum_congr {w : ℕ → ℕ → F} (h : ∀ q p, w q p ≠ 0 → W q p = W₂ q p) : S.bsum W w = S.bsum W₂ w :=
  funext fun i => S.tot_congr fun q p => by
    by_cases e : w q p = 0
    · simp only [e, zero_mul]
    · rw [h q p e]
theorem bsum_add (W D : ℕ → ℕ → K) (w i) : S.bsum (W + D) w i = S.bsum W w i + S.bsum D w i := by
  simp only [bsum, Pi.add_apply, map_add, nat_add, mul_add, tot_add]
theorem bsum_nil {D : ℕ → ℕ → K} {w : ℕ → ℕ → F} (h : ∀ q p, w q p ≠ 0 → D q p = 0) (i : ℕ) :
    S.bsum D w i = 0 := by
  rw [S.bsum_congr (W₂ := 0) h]
  simp only [bsum, Pi.zero_apply, map_zero, nat_zero, mul_zero, tot_zero]
omit [CharP F 2] in
theorem ϖ_rng {q p : ℕ} (h : S.ϖ c q p ≠ 0) : 64 ≤ p ∧ p < 96 := by_contra fun n => h (if_neg n)
theorem ς'_add (Y : Fin S.nr → Fin 256 → K) (i : ℕ) :
    S.ς' (W + S.put Y 0) c i = S.ς' W c i + S.lam₂ c * S.bsum (S.put Y 0) (S.ϖ c) i := by
  have : S.bsum (S.put Y 0) (S.w₀ c) i = 0 := S.bsum_nil (fun q p h => if_neg fun l => h (if_neg (by omega))) i
  simp only [ς', bsum_add, this]; ring

/-- the values under the pads do not read W on I_q and I_p -/
theorem plain_congr (h : ∀ q p, 256 ≤ p ∨ (64 ≤ p ∧ p ≤ 96) → W q p = W₂ q p) (G : ℕ → F) :
    S.plain P W G c = S.plain P W₂ G c := by
  have e : ∀ q p, 256 ≤ p → W q p = W₂ q p := fun q p hp => h q p (.inl hp)
  have a : S.abc P W = S.abc P W₂ := by funext κ v; simp only [abc, S.z_congr e]
  have b : S.tab P W c = S.tab P W₂ c := by funext κ l v; simp only [tab, a, S.ent_congr P e]
  have d : S.zbar W c = S.zbar W₂ c := by funext y; simp only [zbar, S.z_congr e]
  have o := S.bsum_congr (w := S.ϖ c) fun q p n => h q p (.inr (by have := S.ϖ_rng c n; omega))
  funext κ
  rcases κ with i | ⟨i, t⟩ | (_ | _) | ⟨l, t⟩ | ⟨i, t⟩ | _ | ⟨i, t⟩
  · simp only [plain, Pi₁, a]
  · simp only [plain, g₂, b]
  · simp only [plain, va, b]
  · rfl
  · simp only [plain, va, b]
  · simp only [plain, d]
  · simp only [plain, o]; rw [h _ _ (.inr (by omega))]
  · simp only [plain, hS]
    refine congrArg (fun h : F[X] => h.coeff _) ?_
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
    by_cases hp : p < 256 ∧ (p < 64 ∨ 96 < p)
    · simp only [S.Ω_nil P c _ hp.1 hp.2, lin, ext_nil, map_zero, mul_zero, add_zero]
    · simp only [funext fun q => congrArg ι (h q p (by omega))]

/-- only step 3 reads G, at the pads of step 4 -/
theorem plain_G (G G₂ : ℕ → F) (κ : S.Pd) (h : (∃ b, κ = s3 b) → ∀ l b, G (S.pos (s4 l b)) = G₂ (S.pos (s4 l b))) :
    S.plain P W G c κ = S.plain P W G₂ c κ := by
  rcases κ with i | ⟨i, t⟩ | (_ | _) | ⟨l, t⟩ | ⟨i, t⟩ | _ | ⟨i, t⟩
  case s3.false => simp only [plain, h ⟨_, rfl⟩]
  case s3.true => simp only [plain, h ⟨_, rfl⟩]
  all_goals simp only [plain]

theorem pads_inj (h : S.lam₁ c ≠ 0) (W : ℕ → ℕ → K) (G₀ : ℕ → F) (G : (S.Pd → F) → ℕ → F)
    (hG : ∀ τ κ, G τ (S.pos κ) = G₀ (S.pos κ) + τ κ / S.scl c κ) :
    Function.Injective fun τ => S.sent P W (G τ) c := by
  intro τ τ' e
  have one : ∀ κ, ((∃ b, κ = s3 b) → ∀ l b, τ (s4 l b) = τ' (s4 l b)) → τ κ = τ' κ := fun κ q => by
    have := congrFun e κ
    simp only [sent, hG] at this
    rw [S.plain_G P c (G τ) (G τ') κ fun r l b => by rw [hG, hG, q r]] at this
    have s := S.scl_ne c h κ
    exact (div_left_inj' s).mp (add_left_cancel (mul_left_cancel₀ s (add_left_cancel this)))
  exact funext fun κ => one κ fun _ l b => one _ fun ⟨_, r⟩ => nomatch r

theorem exists_bits (h : AddSubgroup.closure {v | ∃ q < S.nr, ∃ p, 64 ≤ p ∧ p < 96 ∧ v = S.ϖ c q p} = ⊤)
    (τ : Fin 64 → F) : ∃ Y, ∀ i : Fin 64, S.bsum (S.put Y 0) (S.ϖ c) i = τ i := by
  let L : (Fin S.nr → Fin 256 → K) →+ (Fin 64 → F) :=
    AddMonoidHom.mk' (fun Y i => S.bsum (S.put Y 0) (S.ϖ c) i)
      fun a b => funext fun i => by rw [put_add, bsum_add]; rfl
  have one : ∀ (i : Fin 64) (v : F), Pi.single i v ∈ L.range := fun i v => by
    have : AddSubgroup.closure {v | ∃ q < S.nr, ∃ p, 64 ≤ p ∧ p < 96 ∧ v = S.ϖ c q p}
        ≤ L.range.comap (AddMonoidHom.single (fun _ : Fin 64 => F) i) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨q, a, p, b, d, rfl⟩
      refine ⟨S.zn fun q' p' => if q' = q ∧ p' = p then S.bits.symm (Pi.single i 1) else 0, funext fun i' => ?_⟩
      show S.bsum _ _ i' = (Pi.single i (S.ϖ c q p) : Fin 64 → F) i'
      rw [bsum, S.tot_single a (show p < _ by have := S.cube.1; omega)]
      · rw [put0, nat_zn, if_pos ⟨a, by omega⟩, if_pos ⟨rfl, rfl⟩, AddEquiv.apply_symm_apply, nat_fin]
        by_cases e : i' = i
        · subst e; simp
        · simp [e]
      · intro u' j' e
        rw [put0, nat_zn, if_neg e, ite_self, map_zero, nat_zero, map_zero, mul_zero]
    exact this (h ▸ AddSubgroup.mem_top v)
  obtain ⟨Y, e⟩ : τ ∈ L.range := by
    rw [← Finset.univ_sum_single τ]; exact sum_mem fun i _ => one i _
  exact ⟨Y, congrFun e⟩

omit [CharP F 2]
theorem exists_rows (h : Submodule.span K {v | ∃ q < S.nr, v = eqn S.k (S.r'' c) q} = ⊤) (δ : ℕ → F) :
    ∃ Y : Fin S.nr → Fin 256 → K, (∀ q p, δ p = 0 → S.put Y 0 q p = 0) ∧
      ∀ p, S.fW (S.put Y 0) c p = if p < 256 then δ p else 0 := by
  have one : ∀ v : F, ∃ a : ℕ → K, (∀ q, S.nr ≤ q → a q = 0) ∧ ext S.k (S.r'' c) (fun q => ι (a q)) 0 = v := fun v => by
    have m : v ∈ Submodule.span K {v | ∃ q < S.nr, v = eqn S.k (S.r'' c) q} := h ▸ Submodule.mem_top
    induction m using Submodule.span_induction with
    | mem v m =>
      obtain ⟨q, l, rfl⟩ := m
      refine ⟨fun q' => if q' = q then 1 else 0, fun _ _ => if_neg (by omega), ?_⟩
      rw [ext_top, sum_eq_single q (fun q' _ e => by simp [e])
        fun a => absurd (mem_range.mpr (l.trans_le S.rows.2)) a]
      simp
    | zero => exact ⟨0, fun _ _ => rfl, by simp only [Pi.zero_apply, map_zero, ext_nil]⟩
    | add v w _ _ p q =>
      obtain ⟨a, a0, rfl⟩ := p; obtain ⟨b, b0, rfl⟩ := q
      exact ⟨a + b, fun ν l => by simp [a0 ν l, b0 ν l], by simp only [Pi.add_apply, map_add, ext_plus]⟩
    | smul r v _ p =>
      obtain ⟨a, a0, rfl⟩ := p
      refine ⟨fun ν => r * a ν, fun ν l => by simp [a0 ν l], ?_⟩
      simp only [ext, Algebra.smul_def, mul_sum, map_mul]
      exact sum_congr rfl fun _ _ => by ring
  choose a a0 e using one
  refine ⟨S.zn fun q p => if δ p = 0 then 0 else a (δ p) q, fun q p d => by simp [put0, nat_zn, d], fun p => ?_⟩
  split_ifs with l
  · by_cases d : δ p = 0
    · rw [d]; exact S.fW_nil c fun q => by simp [put0, nat_zn, d]
    · rw [← e (δ p), fW]
      refine congrArg (fun A => ext S.k (S.r'' c) A 0) (funext fun q => ?_)
      rw [put0, nat_zn, if_neg d]
      split_ifs with t
      · rfl
      · rw [a0 _ q (by omega)]
  · exact S.fW_nil c fun q => by simp [put0, nat_zn, l]

theorem opn_inj : Function.Injective (S.opn c) := fun _ _ e => congrArg Prod.fst (S.strata.injective e)

theorem exists_cols [Finite K] (τ : Fin S.t → Fin S.nr → K) :
    ∃ Y : Fin S.nr → Fin 256 → K, (∀ q p, 64 ≤ p → S.put Y 0 q p = 0) ∧
      ∀ i (q : Fin S.nr), S.encK (S.put Y 0 q) (S.opn c i) = τ i q := by
  have t := S.strata_rng.1
  let L : (Fin S.t → K) →+ (Fin S.t → K) := AddMonoidHom.mk'
    (fun a i => ∑ p : Fin S.t, a p * (χ K p).eval (S.ω (S.opn c i)))
    fun a b => funext fun j => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a e
    have li := ((⟨χ K, χ_deg⟩ : Polynomial.Sequence K).linearIndependent).comp
      (fun p : Fin S.t => (p : ℕ)) Fin.val_injective
    refine funext (Fintype.linearIndependent_iff.mp li a ?_)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v := fun i => S.ω (S.opn c i)) univ
      (fun i _ j _ q => S.opn_inj c (S.ω.injective q)) ?_ fun j _ => ?_
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun p _ => ?_)
      refine (degree_smul_le _ _).trans_lt ?_
      show (χ K p).degree < _
      rw [χ_deg, card_univ, Fintype.card_fin]
      exact_mod_cast p.2
    · simp only [eval_finset_sum, eval_smul, smul_eq_mul]
      exact congrFun e j
  choose a e using fun q : Fin S.nr => Finite.injective_iff_surjective.mp inj fun j => τ j q
  refine ⟨S.zn fun q p => nat (nat a q) p, fun q p l => ?_, fun j q => ?_⟩
  · rw [put0, nat_zn, nat_ge _ (show S.t ≤ p by omega), ite_self]
  · have : S.put (S.zn fun q p => nat (nat a q) p) 0 q = nat (a q) := funext fun p => by
      rw [put0, nat_zn, nat_fin]
      split_ifs with l
      · rfl
      · exact (nat_ge _ (by have := q.2; omega)).symm
    rw [this, encK, sum_nat (by have := S.cube; omega)]
    exact congrFun (e q) j

/-- a vector with given values at the pads -/
def atPos (τ : S.Pd → F) (p : ℕ) : F := ∑ κ, if S.pos κ = p then τ κ else 0
theorem atPos_pos (τ : S.Pd → F) (κ : S.Pd) : S.atPos τ (S.pos κ) = τ κ := by
  simp only [atPos, S.pos.injective.eq_iff, sum_ite_eq', mem_univ, if_true]
theorem atPos_off (τ : S.Pd → F) {p : ℕ} (h : p < 97) : S.atPos τ p = 0 :=
  sum_eq_zero fun κ _ => if_neg (by have := S.pos_rng κ; omega)
end Setup
end Reproofs.Protocol
