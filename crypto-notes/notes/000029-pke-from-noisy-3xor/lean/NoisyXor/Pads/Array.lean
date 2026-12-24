import NoisyXor.Pads.Layout
import NoisyXor.Pads.Source
import LpnObfuscation.General.Translate
import Shared.Probability.Concentration.CountingEvents

/-! # From a matrix with three parts to an array of tables

We fill the tables with the entries of the matrix. Its simple part is then a short sum of products on the middle set, and its
combinations of public vectors are such a sum on the large set. The points of a subcube of the small set lie in different
slabs. So they err independently, and very few of them do. -/

noncomputable section
namespace NoisyXor.Pads
open Complexity Cryptography Finset LpnObfuscation
open Pke.BiasedNoise.Node (Free)

variable {G : GateSet} {n T f Λ L : ℕ} {P : Type} [Fintype P]

/-- A sum of products need not have a factor for every part. The other parts receive the factor 1. -/
theorem form_of_products {D : Fin T → Str n → Finset (Fin n)} {F : Str n → F2} (name : P → Fin T)
    (φ : Fin (2 ^ Λ) → P → Str n → F2) (blind : ∀ ι p, Free (D (name p)) (φ ι p))
    (eq : ∀ x, F x = ∑ ι, ∏ p, φ ι p x) : IsForm D Λ F := by
  refine ⟨fun ι l x => ∏ p with name p = l, φ ι p x, fun ι l x x' same => ?_, funext fun x => ?_⟩
  · exact prod_congr rfl fun p hp => blind ι p x x' ((mem_filter.1 hp).2 ▸ same)
  · simp only [eq, Finset.sum_apply, Finset.prod_apply, prod_fiberwise]

/-- Independent events whose probabilities add up to at most 1/2 rarely occur in large numbers. -/
theorem pr_many_le {O ι Ω : Type} [Finite O] [Fintype ι] (μ : Law Ω) {row : ι → O} (distinct : Function.Injective row)
    {E : ι → Ω → Prop} [∀ i ω, Decidable (E i ω)] {a : ℕ} (few : Fintype.card ι ≤ 2 ^ a)
    (rare : ∀ i, μ.pr (E i) ≤ 1 / 2 ^ (a + 1)) (J : ℕ) : ((μ.iid O).pr fun s => J ≤ #{i | E i (s (row i))}) ≤ 1 / 2 ^ J := by
  change ((Law.pi fun _ : O => μ).map fun s i => s (row i)).pr (fun s => J ≤ #{i | E i (s i)}) ≤ _
  rw [Law.pi_map_comp _ distinct]
  have nonneg : 0 ≤ ∑ i, μ.pr (E i) := sum_nonneg fun i _ => μ.pr_nonneg _
  have half : ∑ i, μ.pr (E i) ≤ 1 / 2 ^ 1 :=
    (sum_le_card_nsmul _ _ _ fun i _ => rare i).trans ((nsmul_eq_mul ..).trans_le (mul_inv_two_pow_le few (by omega)))
  calc _ ≤ (∑ i, μ.pr (E i)) ^ J / J.factorial := Law.pr_le_card_le_pow_div_factorial (fun _ => μ) univ E J
    _ ≤ (∑ i, μ.pr (E i)) ^ J := div_le_self (by positivity) (mod_cast J.factorial_pos)
    _ ≤ _ := by simpa using pow_le_pow_left₀ nonneg half J

/-- Rare bad outcomes can be replaced by a good one, and the law rounded to uniform coins. -/
theorem exists_good_coins {Ω Y : Type} [Bits Y] [Finite Y] [Nonempty Y] {μ : Law Ω} {F : Ω → Y} {good : Ω → Prop}
    (h : LooksUniform G (L + 2) (μ.map F)) (rare : (μ.pr fun ω => ¬good ω) ≤ 1 / 2 ^ (L + 2)) :
    ∃ (r : ℕ) (draw : Fin (r + 1) → Ω), (∀ k, good (draw k)) ∧ LooksUniform G L (law fun k => F (draw k)) := by
  classical
  obtain ⟨ω₀, -, fine⟩ := μ.exists_not_of_pr_lt_one
    ((rare.trans (inv_two_pow_le (show 1 ≤ L + 2 by omega))).trans_lt (by norm_num))
  obtain ⟨r, draw, -, hidden⟩ := (h.of_rarely_ne (f := fun ω => F (if good ω then ω else ω₀))
    ((μ.pr_mono fun ω ne hω => ne (by rw [ite_eq_left hω])).trans rare)).exists_coins
  exact ⟨r, fun k => if good (draw k) then draw k else ω₀, fun k => by beta_reduce; split_ifs <;> tauto, hidden⟩

namespace Layout
variable (X : Layout n T) (name : P ↪ Fin T) (write : (X.middle → F2) ↪ Str f) {c r : ℕ}

/-- **The words go to the middle set.** -/
theorem form_simple [Nonempty P] (s : Str n → Slab P f (Str n) (2 ^ Λ) r) :
    IsForm X.part Λ fun x => (s (X.slab name x)).simple (X.block name write x) (X.address x) := by
  choose h blind eq using fun o a => ((s o).isSimple a).exists_products
  refine form_of_products (D := X.part) name (fun ι p x => h (X.slab name x) (X.address x) ι p (X.block name write x))
    (fun ι p x x' same => ?_) fun x => eq _ _ _
  obtain ⟨slabs, addresses, blocks⟩ := change_part name write same
  simp only [slabs, addresses]
  exact blind _ _ ι p blocks

omit [Fintype P] in
/-- **The remainder goes to the large set.** -/
theorem form_vectors (vector : (P → Str f) → Fin (2 ^ Λ) → Str n → F2) (weight : Str n → (P → Str f) → Fin (2 ^ Λ) → F2) :
    IsForm X.half Λ fun x =>
      (∑ j, vector (X.block name write x) j (X.address x) * weight (X.slab name x) (X.block name write x) j : F2) := by
  refine form_of_products (D := X.half) id (fun j b x => if b = 0 then vector (X.block name write x) j (X.address x)
    else weight (X.slab name x) (X.block name write x) j) (fun j b x x' same => ?_) fun x => by simp [Fin.prod_univ_two]
  obtain ⟨blocks, addresses, slabs⟩ := change_half name write same
  split_ifs with hb
  · simp only [blocks, addresses hb]
  · simp only [blocks, slabs (Fin.eq_one_of_ne_zero b hb)]

/-- **The errors go to the small set.** -/
theorem pr_not_fewOnes {A : Type} [Fintype A] {μ : Law (Slab P f (Str n) c r)}
    (rare : ∀ y a, (μ.pr fun s => s.error y a ≠ 0) ≤ 1 / 2 ^ (#X.small + 1)) (J : ℕ) :
    ((μ.iid (A × Str n)).pr fun s => ¬∀ α, FewOnes X.small J fun x =>
      (s (α, X.slab name x)).error (X.block name write x) (X.address x)) ≤ Fintype.card (A × Str n) * (1 / 2 ^ J) := by
  classical
  let point (o : Str n) (γ : X.small → F2) : Str n := fun i => if h : i ∈ X.small then γ ⟨i, h⟩ else o i
  let errs (o : Str n) (γ) (s : Slab P f (Str n) c r) : Prop :=
    s.error (X.block name write (point o γ)) (X.address (point o γ)) ≠ 0
  have distinct (o : A × Str n) : Function.Injective fun γ => (o.1, X.slab name (point o.2 γ)) := fun γ γ' same =>
    funext fun i => by
      simpa [slab_apply name (X.small_outside i i.2).1 (X.small_outside i i.2).2, point, i.2] using
        congrFun (congrArg Prod.snd same) i
  refine le_trans (Law.pr_mono _ fun s bad => ?_) (Law.pr_exists_le_card_mul_const _ fun o : A × Str n =>
    pr_many_le μ (distinct o) (E := errs o.2) (a := #X.small) (by simp) (fun _ => rare _ _) J)
  by_contra few
  refine bad fun α o => le_trans ?_ (le_of_not_ge fun many => few ⟨(α, o), many⟩)
  refine card_le_card_of_surjOn (point o) fun x hx => ?_
  simp only [mem_coe, mem_filter] at hx
  obtain ⟨-, inside, one⟩ := hx
  have own : point o (fun i => x i) = x := funext fun i => by by_cases h : i ∈ X.small <;> simp [point, h, inside]
  exact ⟨fun i => x i, by simp [errs, own, one], own⟩

end Layout

/-- A pseudorandom matrix with three parts gives the array that Proposition 8.6 asks for. -/
theorem HasThreeParts.array [Nonempty P] {τ u v : ℕ} (X : Layout n T) (parts : Fintype.card P ≤ T)
    (h : HasThreeParts G P (#X.middle + u) (Str n) (2 ^ (τ * (#X.small + u)))
      (2 ^ (τ * (#X.middle + u))) (1 / 2 ^ (#X.small + 1)) (L + 2 + (v + v + n)))
    (level : L + 2 + (v + v + n) ≤ 2 ^ u) :
    ∃ (r : ℕ) (F : Fin (r + 1) → Generic.Tables v n),
      Quoted.Pseudorandom G (fun k => (F k).flat) (2 ^ L) (Generic.inv L) ∧ ∀ k α β, X.ThreeParts τ u (F k α β) := by
  classical
  obtain ⟨S, secure⟩ := h
  obtain ⟨name⟩ : Nonempty (P ↪ Fin T) := Function.Embedding.nonempty_of_card_le (by simpa using parts)
  obtain ⟨write⟩ : Nonempty ((X.middle → F2) ↪ Str (#X.middle + u)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using two_pow_le (Nat.le_add_right _ u))
  have slabs : Fintype.card ((Str v × Str v) × Str n) ≤ 2 ^ (v + v + n) := by simp [pow_add]
  let table (ω : S.Public × ((Str v × Str v) × Str n → Slab P _ _ (2 ^ (τ * (#X.small + u))) _))
      (e : Str v × Str v × Str n) : F2 :=
    (ω.2 ((e.1, e.2.1), X.slab name e.2.2)).entry (S.vector ω.1) (X.block name write e.2.2) (X.address e.2.2)
  let entry (e : Str v × Str v × Str n) := ((((e.1, e.2.1), X.slab name e.2.2), X.block name write e.2.2), X.address e.2.2)
  have distinct : Function.Injective entry := by
    rintro ⟨α, β, x⟩ ⟨α', β', x'⟩ same
    simp only [entry, Prod.mk.injEq] at same ⊢
    exact ⟨same.1.1.1.1, same.1.1.1.2, Layout.eq_of_same_entry name write same.1.1.2 same.1.2 same.2⟩
  have pseudorandom : LooksUniform G (L + 2) ((S.pub.bind fun w => ((S.slab w).iid _).map (w, ·)).map table) :=
    ((secure.pseudorandom _ (slabs.trans (two_pow_le (by omega)))).mono (by omega)).map
      (f := fun M e => M (entry e).1 (entry e).2) (by fun_prop)
      ((law_comp (law_bijective (Equiv.curry _ _ F2).symm.bijective) fun M e => M (entry e)).trans (law_restrict distinct))
  obtain ⟨r, draw, few_errors, hidden⟩ := exists_good_coins pseudorandom
    (good := fun ω => ∀ α : Str v × Str v, FewOnes X.small (2 ^ u) fun x : Str n =>
      ((ω.2 (α, X.slab name x)).error (X.block name write x) (X.address x) : F2))
    (by exact S.pub.ex_le_const fun w =>
      (X.pr_not_fewOnes name write (secure.rare_error w) _).trans (mul_inv_two_pow_le slabs level))
  refine ⟨r, fun k α β x => table (draw k) (α, β, x),
    (Quoted.pseudorandom_iff (ι := Str v × Str v × Str n) fun k => table (draw k)).2 hidden, fun k α β => ?_⟩
  exact ⟨_, _, _, few_errors k (α, β), X.form_simple name write fun o => (draw k).2 ((α, β), o),
    X.form_vectors name write (S.vector (draw k).1) fun o => ((draw k).2 ((α, β), o)).weight, rfl⟩

end NoisyXor.Pads
