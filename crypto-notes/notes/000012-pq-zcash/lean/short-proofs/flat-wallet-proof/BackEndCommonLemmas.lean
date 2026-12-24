import ExplicitVerifierExtractor
import AlgebraicRounds

/-! Common lemmas for the back ends: change of coins, rejection, bits, embedded cubes. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Pt
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

section Coins
variable {α β C C' : Type}
theorem Pt.Holds.bind_imp {P : β → Prop} {t : Pt α} {f g : α → Pt β} (h : Holds P (t.bind f))
    (hf : ∀ a, Holds P (f a) → Holds P (g a)) : Holds P (t.bind g) := by
  induction t with
  | ret a => exact hf a h
  | round ε M C fin k ih => cases h with | round bad a b => exact .round bad a fun m c e => ih m c (b m c e)
theorem Pt.Wins.bind_imp {P : β → Prop} {t : Pt α} {f g : α → Pt β} (h : Wins P (t.bind f))
    (hf : ∀ a, Wins P (f a) → Wins P (g a)) : Wins P (t.bind g) := by
  induction t with
  | ret a => exact hf a h
  | round ε M C fin k ih => cases h with | round m b => exact .round m fun c => ih m c (b c)

/-- f has fibres of equal size -/
def Bal (f : C' → C) : Prop :=
  ∃ (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (g : C' → Z), Function.Bijective fun c => (f c, g c)
theorem Bal.pr [Fintype C] [Fintype C'] {f : C' → C} (h : Bal f) (p : C → Prop) :
    Pr (fun c => p (f c)) = Pr p := by
  classical
  obtain ⟨Z, _, _, g, h⟩ := h
  have := Fintype.ofFinite Z
  refine (Pr_bij h fun z => p z.1).trans ?_
  rw [Pr_eq_Ex, Pr_eq_Ex, Ex_prod]
  congr 1; funext a
  unfold Ex
  by_cases k : p a <;> simp [k]
theorem Bal.pi {J : Type} [Finite J] {O O' : J → Type} {f : ∀ j, O' j → O j} (h : ∀ j, Bal (f j)) :
    Bal fun (c : ∀ j, O' j) j => f j (c j) := by
  choose Z h1 h2 g h using h
  refine ⟨∀ j, Z j, inferInstance, inferInstance, fun c j => g j (c j), fun a b e => funext fun j =>
    (h j).1 (Prod.ext (congrFun (congrArg Prod.fst e) j) (congrFun (congrArg Prod.snd e) j)), fun z => ?_⟩
  choose c hc using fun j => (h j).2 (z.1 j, z.2 j)
  exact ⟨c, Prod.ext (funext fun j => congrArg Prod.fst (hc j)) (funext fun j => congrArg Prod.snd (hc j))⟩
theorem Bal.prod {f : C' → C} (h : Bal f) : Bal fun c : C' × α => (f c.1, c.2) := by
  obtain ⟨Z, h1, h2, g, h⟩ := h
  refine ⟨Z, h1, h2, fun c => g c.1, fun a b e => ?_, fun z => ?_⟩
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext (h.1 (Prod.ext e.1.1 e.2)) e.1.2
  · obtain ⟨c, hc⟩ := h.2 (z.1.1, z.2)
    simp only [Prod.mk.injEq] at hc
    exact ⟨(c, z.1.2), by simp [hc.1, hc.2]⟩

/-- rejection outside Zs -/
theorem Pr_rej [Fintype C] (Zs : Finset C) (p : Zs → Prop) {d : ℚ} (hd : 0 ≤ d)
    (h : Pr p ≤ d / Zs.card) : Pr (fun c => ∃ h : c ∈ Zs, p ⟨c, h⟩) ≤ d / Fintype.card C := by
  classical
  rcases Zs.eq_empty_or_nonempty with rfl | hZ
  · rw [Pr_false fun c ⟨h, _⟩ => by simp at h]; positivity
  unfold Pr at h ⊢
  rw [Fintype.card_coe, div_le_div_iff_of_pos_right (by exact_mod_cast hZ.card_pos)] at h
  refine div_le_div_of_nonneg_right (le_trans ?_ h) (by positivity)
  norm_cast
  refine le_trans (card_le_card fun c hc => ?_) (card_image_le (f := Subtype.val))
  obtain ⟨a, b⟩ := UniformProbability.mf hc
  exact mem_image.2 ⟨⟨c, a⟩, by simpa using b, rfl⟩

/-- iid query fields in C, rejected unless ok; pt names the abscissa -/
theorem query_fields [Fintype C] {S : Type} [Fintype S] [DecidableEq S] (ok : C → Prop) (pt : C → α)
    (hi : Set.InjOn pt {c | ok c}) {a : ℕ} (A : Finset α) (hA : A.card < a) :
    Pr (fun ω : S → C => ∀ s, ok (ω s) ∧ pt (ω s) ∈ A) ≤
      (((a - 1 : ℕ) : ℚ) / Fintype.card C) ^ Fintype.card S := by
  classical
  have e : Function.Bijective fun (ω : S → (univ : Finset C)) s => (ω s).1 :=
    ⟨fun a b e => funext fun s => Subtype.ext (congrFun e s), fun ω => ⟨fun s => ⟨ω s, mem_univ _⟩, rfl⟩⟩
  rw [← Pr_bij e]
  refine le_trans (Pr_mono fun ω h s => ?_) (query_iid univ (univ.filter fun c => ok c ∧ pt c ∈ A)
    (lt_of_le_of_lt (card_le_card_of_injOn pt (fun c h => (UniformProbability.mf (mem_coe.1 h)).2)
      fun a x b y => hi (UniformProbability.mf (mem_coe.1 x)).1 (UniformProbability.mf (mem_coe.1 y)).1) hA))
  simpa using h s
end Coins

section FixedVals
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K]
theorem PinOK.bal {G : Type} [AddCommGroup G] [Module F G] [Finite G] {Ω Ω' : Type} [Fintype Ω]
    [Fintype Ω'] {ξ : Ω → J → K} {φ : Ω → J → R → K} {x : ι → F} {v : ι → R → F} {κ a D' σ0 : ℕ} {e g : ℚ}
    (h : PinOK G ξ φ x v κ a D' σ0 e g) {f : Ω' → Ω} (hf : Bal f) :
    PinOK G (fun ω => ξ (f ω)) (fun ω => φ (f ω)) x v κ a D' σ0 e g :=
  let ⟨bad, a1, a2⟩ := h
  ⟨fun ω => bad (f ω), (hf.pr bad).le.trans a1, fun ω => a2 (f ω)⟩

open Classical in
/-- ξ = ρ - (low(Tr ρ) - o) u1 lands in the class {low(Tr ξ) = o} -/
noncomputable def pinMap (low : F →+ F) (hl : ∀ a, low (low a) = low a) {u1 : K}
    (hu : Algebra.trace F K u1 = 1) {o : F} (ho : low o = o) (ρ : K) :
    tcl K (univ.filter fun c => low c = o) :=
  ⟨ρ - (low (Algebra.trace F K ρ) - o) • u1, mem_tcl.2 (by simp [hu, hl, ho])⟩
theorem pinMap_bal (low : F →+ F) (hl : ∀ a, low (low a) = low a) {u1 : K}
    (hu : Algebra.trace F K u1 = 1) {o : F} (ho : low o = o) : Bal (pinMap low hl hu ho) := by
  refine ⟨{t // low t = t}, inferInstance, ⟨⟨o, ho⟩⟩, fun ρ => ⟨low (Algebra.trace F K ρ), hl _⟩,
    fun a b e => ?_, fun ⟨⟨ξ, h⟩, t, ht⟩ => ⟨ξ + (t - o) • u1, ?_⟩⟩
  · simp only [pinMap, Prod.mk.injEq, Subtype.mk.injEq] at e
    have := e.1
    rwa [e.2, sub_left_inj] at this
  · have : low (Algebra.trace F K ξ) = o := by simpa using mem_tcl.1 h
    simp [pinMap, hu, ht, ho, this]
end FixedVals

section Bits
variable {F0 L K U : Type} [Field F0] [Field L] [Finite L] [Field K] [Fintype K] [Algebra F0 L]
  [Algebra L K] [Algebra F0 K] [IsScalarTower F0 L K] [Fintype U] [DecidableEq U]

/-- symbols in L, bits in F0, Frobenius fr of K over F0, [L:F0] = 2^l -/
structure BitD (F0 L K U : Type) [Field F0] [Field L] [Field K] [Algebra F0 L] [DecidableEq U] (l : ℕ) where
  e : Basis U F0 L
  es : U → L
  dual : ∀ c c', Algebra.trace F0 L (es c * e c') = if c = c' then 1 else 0
  fr : RingAut K
  hfr : ∀ a, fr a = a ^ Nat.card F0
  rk : finrank F0 L = 2 ^ l

variable {l : ℕ} (B : BitD F0 L K U l)
lemma BitD.pow (o : ℕ) (a : K) : (B.fr ^ o) a = a ^ Nat.card F0 ^ o := by
  induction o with
  | zero => simp
  | succ o ih => rw [pow_succ', RingAut.mul_apply', ih, B.hfr, pow_succ, pow_mul]
/-- Σ_u w_u fr^o(e*_u) -/
def BitD.ga (w : U → K) (o : ℕ) : K := ∑ u, w u * (B.fr ^ o) (algebraMap L K (B.es u))
/-- the weight of a symbol after the rounds -/
def BitD.wt (x : Fin l → K) (w : U → K) : K :=
  ∑ o ∈ range (2 ^ l), co B.fr l x o * (B.fr⁻¹ ^ o) (B.ga w o)
def BitD.rounds (ε : ℚ) : K → Pt ((Fin l → K) × K) :=
  iter ε K l fun b x m v => v - (B.fr ^ 2 ^ (b.rev : ℕ)) m + x * m
lemma BitD.bits (w : U → K) (s : L) : ∑ u, w u * algebraMap F0 K (B.e.repr s u) =
    ∑ o ∈ range (2 ^ l), B.ga w o * (B.fr ^ o) (algebraMap L K s) := by
  simp only [IsScalarTower.algebraMap_apply F0 L K, bit_eq B.e B.es B.dual, B.rk, map_sum, map_mul,
    map_pow, BitD.ga, B.pow, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- Frobenius rounds: a claim on bits (plus Σ fr^h Y) becomes a claim on symbols -/
theorem BitD.rd {ε : ℚ} (hε : 1 / (Fintype.card K : ℚ) ≤ ε) {I : Type} [Fintype I] (W : I → U → K)
    (Om : I → L) (Y : Fin l → K) (ρ : K) :
    Rd (B.rounds ε) (fun _ => True)
      (∑ i, ∑ u, W i u * algebraMap F0 K (B.e.repr (Om i) u) + ∑ b, (B.fr ^ 2 ^ (b.rev : ℕ)) (Y b) + ρ)
      fun x => ∑ i, B.wt x (W i) * algebraMap L K (Om i) + ∑ b, x b * Y b + ρ := by
  have lt : ∀ b : Fin l, 2 ^ (b.rev : ℕ) ∈ range (2 ^ l) := fun b =>
    mem_range.2 (Nat.pow_lt_pow_right (by norm_num) b.rev.2)
  have := frob_rounds B.fr hε l (fun o => ∑ i, B.ga (W i) o * (B.fr ^ o) (algebraMap L K (Om i)) +
    ∑ b : Fin l, if o = 2 ^ (b.rev : ℕ) then (B.fr ^ o) (Y b) else 0) ρ
  convert this using 1
  · rfl
  · simp
  · rw [sum_add_distrib, sum_comm (s := range _), sum_comm (s := range _)]
    simp only [B.bits, sum_ite_eq', lt, ite_true]
  · funext x
    have ai : ∀ (g : RingAut K) (c : Prop) [Decidable c] (a b : K), g (ite c a b) = ite c (g a) (g b) :=
      fun g c _ a b => apply_ite g c a b
    simp only [map_add, map_sum, map_mul, inv_pow_pow, mul_add, sum_add_distrib, mul_sum,
      ai, map_zero, mul_ite, mul_zero]
    rw [sum_comm (s := range _), sum_comm (s := range _)]
    simp only [sum_ite_eq', lt, ite_true, co_pow, BitD.wt, sum_mul, mul_assoc]

end Bits

section Emb
variable {K V W I : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [Fintype I] {l : ℕ}
lemma sum_ext {A C : Type} [Fintype C] [AddCommMonoid A] {r : I → C} (hr : Function.Injective r)
    (T : I → V) (f : C → V → A) (h0 : ∀ c, f c 0 = 0) :
    ∑ c, f c (Function.extend r T 0 c) = ∑ i, f (r i) (T i) :=
  (Fintype.sum_of_injective r hr _ _ (fun c h => by
    rw [Function.extend_apply' _ _ _ h]; exact h0 c) fun i => by rw [hr.extend_apply]).symm
/-- eq(x, c) = Π_b eqw (x b) (c b), used below at c = r i -/
def eqv (x : Fin l → K) (c : Fin l → Bool) : K := ∏ b, eqw (x b) (c b)
variable {r : I → Fin l → Bool} (hr : Function.Injective r)
include hr
lemma tfold_ext (x : Fin l → K) (T : I → V) : tfold eqw x (Function.extend r T 0) = ∑ i, eqv x (r i) • T i :=
  sum_ext hr T (fun c a => eqv x c • a) (by simp)
omit hr in
def k2 (ε : ℚ) (l : ℕ) : K → Pt ((Fin l → K) × K) :=
  iter ε (K × K) l fun _ x m v => m.1 + (v - 2 * m.1 - m.2) * x + m.2 * x ^ 2
theorem quad_rd (β : V →ₗ[K] W →ₗ[K] K) {ε : ℚ} (hε : 2 / (Fintype.card K : ℚ) ≤ ε) (A : I → V) (B : I → W) :
    Rd (k2 ε l) (fun _ => True) (∑ i, β (A i) (B i))
      fun x => β (∑ i, eqv x (r i) • A i) (∑ i, eqv x (r i) • B i) := by
  have := quad_rounds β hε (Function.extend r A 0) (Function.extend r B 0) 0
  rw [sum_ext hr A (fun c a => β a (Function.extend r B 0 c)) (by simp)] at this
  simpa only [k2, tfold_ext hr, hr.extend_apply, mul_zero, add_zero, implies_true] using this
theorem quad_alive {ε : ℚ} (hε : 2 / (Fintype.card K : ℚ) ≤ ε) (T : I → V) (h : T ≠ 0) (v : K) :
    Holds (fun o => ∑ i, eqv o.1 (r i) • T i ≠ 0) (k2 ε l v) :=
  (alive oneRoot_eqw (le_trans (by gcongr; norm_num) hε) l _ v (Function.extend r T 0) fun e => h
    (funext fun i => by simpa [hr.extend_apply] using congrFun e (r i))).mono fun o k => by
      rwa [tfold_ext hr] at k
omit hr in
def sumB (I : Type) [Fintype I] (β : V →ₗ[K] W →ₗ[K] K) : (I → V) →ₗ[K] (I → W) →ₗ[K] K :=
  LinearMap.mk₂ K (fun a b => ∑ i, β (a i) (b i)) (by simp [sum_add_distrib]) (by simp [mul_sum])
    (by simp [sum_add_distrib]) (by simp [mul_sum])
omit hr in
@[simp] lemma sumB_apply (β : V →ₗ[K] W →ₗ[K] K) (a b) : sumB I β a b = ∑ i, β (a i) (b i) := rfl
end Emb
end SampledLists
#print axioms SampledLists.pinMap_bal
#print axioms SampledLists.PinOK.bal
#print axioms SampledLists.Bal.pi
#print axioms SampledLists.Pr_rej
#print axioms SampledLists.query_fields
#print axioms SampledLists.BitD.rd
#print axioms SampledLists.quad_rd
