import PlainMinRank.Rules.Noise
import PlainMinRank.Definitions.Primitives

/-!
# Monotonicity (Lemma 13.1)

A problem stays hard when public elements or noise are added, and when rows, columns or noisy codewords are deleted.
-/

noncomputable section
namespace PlainMinRank
open Complexity Noise

variable {Ω K K' I I' V W : Type} [Fintype K] [Fintype K'] [Finite I] [Finite I'] [AddCommGroup V] [Finite V] [AddCommGroup W]
  [Finite W] {𝒟 : Tests} {ε ε' : ℝ}

/-- What looks uniform still does after a random surjective affine map. -/
theorem Tests.Near.unif_process {μ : Law V} (h : 𝒟.Near ε μ (unif V)) (coins : Law Ω) (f : Ω → V → W)
    (onto : ∀ ω, Function.Surjective (f ω)) (hf : ∀ ω, Affine (f ω) := by affine) :
    𝒟.Near ε (coins.bind fun ω => μ.map (f ω)) (unif W) :=
  (h.process coins f hf).congr rfl ((coins.bind_congr fun ω => law_of_onto _ (onto ω) (hf ω)).trans (coins.bind_const _))

theorem Tests.Near.unif_map {μ : Law V} (h : 𝒟.Near ε μ (unif V)) (f : V → W) (onto : Function.Surjective f)
    (hf : Affine f := by affine) : 𝒟.Near ε (μ.map f) (unif W) := (h.map f hf).congr rfl (law_of_onto f onto hf)

variable [Module F2 V] [Module F2 W]

/-- A uniform list of public elements, and codewords with independent uniform secrets and jointly distributed noise. -/
def noisyCodewords (K : Type) [Fintype K] (ν : Law (I → V)) : Law ((K → V) × (I → V)) :=
  (unif (K → V)).bind fun A => (unif (I → K → F2)).bind fun s => ν.map fun E => (A, fun i => codeword A (s i) + E i)

/-- The same with one codeword. -/
def noisyCodeword (K : Type) [Fintype K] (ν : Law V) : Law ((K → V) × V) :=
  (unif (K → V)).bind fun A => (unif (K → F2)).bind fun s => ν.map fun E => (A, codeword A s + E)

namespace Tests.Near
variable {ν : Law (I → V)}

/-- The reduction appends uniform public elements, and adds a uniform combination of them to each codeword. -/
theorem more_public (h : 𝒟.Near ε (noisyCodewords K ν) (unif _)) (card : Fintype.card K ≤ Fintype.card K') :
    𝒟.Near ε (noisyCodewords K' ν) (unif _) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le card
  have e : K' ≃ K ⊕ Fin d := Fintype.equivOfCardEq (by simpa using hd)
  have split {X : Type} (A : K' → X) :
      (fun k => Sum.elim (fun k => A (e.symm (.inl k))) (fun k => A (e.symm (.inr k))) (e k)) = A :=
    funext fun k => by obtain ⟨k | k, rfl⟩ := e.symm.surjective k <;> simp
  have lists := law_of_onto (fun (A : (K → V) × (Fin d → V)) k => Sum.elim A.1 A.2 (e k)) fun A => ⟨(_, _), split A⟩
  have secrets := law_of_onto (fun (s : (I → K → F2) × (I → Fin d → F2)) i k => Sum.elim (s.1 i) (s.2 i) (e k)) fun s =>
    ⟨(_, _), funext fun i => split (s i)⟩
  have fresh := (h.process' (unif (Fin d → V)) fun x A' => (x, A')).congr rfl unif_prod_unif
  refine (fresh.unif_process (unif (I → Fin d → F2))
    (fun s x => (fun k => Sum.elim x.1.1 x.2 (e k), fun i => x.1.2 i + codeword x.2 (s i))) fun s y =>
      ⟨((_, fun i => y.2 i + codeword _ (s i)), _), Prod.ext (split y.1) (funext fun i => add_add_cancel_right _ _)⟩).congr ?_ rfl
  rw [noisyCodewords, noisyCodewords, ← lists, ← secrets]
  same_law s' A s E A'
  refine Prod.ext rfl (funext fun i => (add_right_comm _ _ _).trans (congrArg (· + E i) ?_))
  exact ((Equiv.sum_comp e fun k => Sum.elim (s i) (s' i) k • Sum.elim A A' k).trans (Fintype.sum_sum_type _)).symm

/-- The reduction adds independent noise. -/
theorem more_noise (h : 𝒟.Near ε (noisyCodewords K ν) (unif _)) (ν' : Law (I → V)) :
    𝒟.Near ε (noisyCodewords K (plus ν ν')) (unif _) := by
  refine (h.unif_process ν' (fun E x => (x.1, x.2 + E)) fun E y => ⟨(y.1, y.2 - E), by simp⟩).congr ?_ rfl
  unfold noisyCodewords plus
  same_law E' A s E
  exact Prod.ext rfl (funext fun i => add_assoc _ _ _)

/-- The reduction drops codewords, and applies a surjective linear map to everything. -/
theorem fewer_entries (h : 𝒟.Near ε (noisyCodewords K ν) (unif _)) (π : V →+ W) (onto : Function.Surjective π) (e : I' ↪ I) :
    𝒟.Near ε (noisyCodewords K (ν.map fun E i => π (E (e i)))) (unif _) := by
  choose lift eq using onto
  have lists := law_of_onto (fun (A : K → V) k => π (A k)) fun A => ⟨fun k => lift (A k), funext fun _ => eq _⟩
  have secrets := law_of_onto (fun (s : I → K → F2) i => s (e i)) e.injective.surjective_comp_right
  refine (h.unif_map (fun x => (fun k => π (x.1 k), fun i => π (x.2 (e i)))) fun y =>
    ⟨(fun k => lift (y.1 k), fun i => lift (Function.extend e y.2 0 i)),
      by simp only [eq, e.injective.extend_apply]⟩).congr ?_ rfl
  rw [noisyCodewords, noisyCodewords, ← lists, ← secrets]
  same_law A s E
  simp only [map_add, map_codeword]

end Tests.Near

/-- The noise `ν` hides a uniform code with `K` public elements. -/
def Tests.HidesCode (𝒟 : Tests) (ε : ℝ) (K : ℕ) (ν : Law V) : Prop := 𝒟.Near ε (noisyCodeword (Fin K) ν) (unif _)

namespace Tests
variable {K K' : ℕ} {ν ν' : Law V}

theorem hides_unif_iff : 𝒟.Hides ε (unif (Fin K → V)) ν ↔ 𝒟.HidesCode ε K ν :=
  pseudorandom_iff_near_unif (Law.prod_map_fst _ _)

theorem hidesCode_iff :
    𝒟.HidesCode ε K ν ↔ 𝒟.Near ε (noisyCodewords (Fin K) (ν.map fun E (_ : Fin 1) => E)) (unif _) := by
  have one {X : Type} (x : Fin 1 → X) : (fun _ => x 0) = x := funext fun i => congrArg x (Subsingleton.elim _ _)
  have : noisyCodewords (Fin K) (ν.map fun E (_ : Fin 1) => E) = (noisyCodeword (Fin K) ν).map fun x => (x.1, fun _ => x.2) := by
    rw [noisyCodewords, ← law_of_onto (fun (s : Fin K → F2) (_ : Fin 1) => s) fun s => ⟨_, one s⟩]
    rfl
  rw [this]
  exact ⟨fun h => Near.unif_map h (fun x => (x.1, fun _ : Fin 1 => x.2)) fun y => ⟨(y.1, y.2 0), Prod.ext rfl (one _)⟩,
    fun h => h.unif_map (fun x => (x.1, x.2 0)) fun y => ⟨(y.1, fun _ => y.2), rfl⟩⟩

namespace HidesCode

theorem mono (h : 𝒟.HidesCode ε K ν) (hε : ε ≤ ε') (hK : K ≤ K') : 𝒟.HidesCode ε' K' ν :=
  hidesCode_iff.2 (((hidesCode_iff.1 h).more_public (by simpa using hK)).mono hε)

theorem plus (h : 𝒟.HidesCode ε K ν) (ν' : Law V) : 𝒟.HidesCode ε K (plus ν ν') :=
  hidesCode_iff.2 ((hidesCode_iff.1 h).more_noise (ν'.map fun E _ => E))

theorem image (h : 𝒟.HidesCode ε K ν) (π : V →+ W) (onto : Function.Surjective π) : 𝒟.HidesCode ε K (ν.map π) :=
  hidesCode_iff.2 ((hidesCode_iff.1 h).fewer_entries π onto (.refl _))

/-- The noise may be replaced by indistinguishable noise. -/
theorem of_near (h : 𝒟.HidesCode ε K ν) (near : 𝒟.Near ε' ν' ν) : 𝒟.HidesCode (ε' + ε) K ν' :=
  Near.trans (.bind _ fun A _ => .bind _ fun s _ => near.map fun E => (A, codeword A s + E)) h

/-- Uniform noise hides everything. -/
theorem of_unif (hε : 0 ≤ ε) : 𝒟.HidesCode ε K (unif V) := Near.of_eq hε <| by
  rw [← unif_prod_unif]
  refine Law.bind_congr _ fun A => Eq.trans (Law.bind_congr _ fun s => ?_) ((unif (Fin K → F2)).bind_const _)
  exact law_comp (law_add_left (codeword A s)) fun E => (A, E)

end HidesCode
end Tests

/-! ## The three problems -/

variable {p p' m m' b b' K K' r r' v v' a a' w w' : ℕ}

theorem supportLearning_eq : supportLearning m b K r v = noisyCodewords (Fin K) (left r) := rfl

theorem twoSidedMinRank_eq : twoSidedMinRank p m b K a w = noisyCodeword (Fin K) (twoSided a w) := by
  unfold twoSidedMinRank noisyCodeword twoSided plus left right withLeft withRight
  same_law
  rfl

/-- MinRank is a product pad. -/
theorem near_minRank_iff_hides : 𝒟.Near ε (minRank m b K r) (unif _) ↔
    𝒟.Hides ε (unif (Fin K → Mat m b)) (law fun f : Mat m r × Mat r b => f.1 * f.2) := by
  rw [Tests.hides_unif_iff, law_prod]
  rfl

/-- MinRank is support learning with one noisy codeword. -/
theorem near_minRank_iff : 𝒟.Near ε (minRank m b K r) (unif _) ↔ 𝒟.Near ε (supportLearning m b K r 1) (unif _) := by
  have one := law_of_onto (fun (R : Mat r b) (_ : Fin 1) => R) fun R => ⟨R 0, funext fun i => congrArg R (Subsingleton.elim _ _)⟩
  rw [near_minRank_iff_hides, Tests.hides_unif_iff, Tests.hidesCode_iff, law_prod, supportLearning, ← one]
  rfl

/-- **Lemma 13.1(a).** -/
theorem Tests.Near.supportLearning_mono (h : 𝒟.Near ε (supportLearning m b K r v) (unif _)) (rows : m' ≤ m) (columns : b' ≤ b)
    (hK : K ≤ K') (rank : r ≤ r') (words : v' ≤ v) : 𝒟.Near ε (supportLearning m' b' K' r' v') (unif _) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le rank
  rw [supportLearning_eq] at h ⊢
  rw [left_add, ← map_restrict_left (Fin.castLEEmb words) (Fin.castLEEmb rows) (Fin.castLEEmb columns) r]
  refine ((h.fewer_entries (.mk' (·.submatrix (Fin.castLEEmb rows) (Fin.castLEEmb columns)) fun _ _ => rfl) (fun E => ?_)
    (Fin.castLEEmb words)).more_noise _).more_public (by simpa using hK)
  obtain ⟨F, hF⟩ := restrict_onto (.refl Unit) (Fin.castLEEmb rows) (Fin.castLEEmb columns) fun _ => E
  exact ⟨F (), congrFun hF ()⟩

/-- **Lemma 13.1(a)** for MinRank. -/
theorem Tests.Near.minRank_mono (h : 𝒟.Near ε (minRank m b K r) (unif _)) (rows : m' ≤ m) (columns : b' ≤ b) (hK : K ≤ K')
    (rank : r ≤ r') : 𝒟.Near ε (minRank m' b' K' r') (unif _) :=
  near_minRank_iff.2 ((near_minRank_iff.1 h).supportLearning_mono rows columns hK rank le_rfl)

/-- **Lemma 13.1(b).** -/
theorem Tests.Near.twoSidedMinRank_mono (h : 𝒟.Near ε (twoSidedMinRank p m b K a w) (unif _)) (rows : p' ≤ p)
    (columns : m' ≤ m) (members : b' ≤ b) (hK : K ≤ K') (first : a ≤ a') (second : w ≤ w') :
    𝒟.Near ε (twoSidedMinRank p' m' b' K' a' w') (unif _) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le first
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le second
  rw [twoSidedMinRank_eq] at h ⊢
  rw [twoSided_add, ← map_restrict_twoSided (Fin.castLEEmb members) (Fin.castLEEmb rows) (Fin.castLEEmb columns) a w]
  exact ((Tests.HidesCode.image h _ (restrict_onto _ _ _)).plus _).mono le_rfl hK

end PlainMinRank
