import DecodingToLWE.Attackers.Hybrids
import DecodingToLWE.Definitions.Problems

/-! # The public key and an encryption of zero are pseudorandom (Theorem 12.4, security)

Both are LWE samples with regular secrets. Replace the columns of Y by uniform vectors one at a time. After that, the ciphertext
consists of `n` samples with errors, from the matrix Aᵀ, and `l` samples without, from Yᵀ. The number `K` bounds all sizes. -/

noncomputable section
namespace DecodingToLWE.Scheme
open Complexity Cryptography Matrix Noise

abbrev PublicKey (q n l : ℕ) := Matrix (Fin n) (Fin n) (ZMod q) × (Fin l → Fin n → ZMod q)

abbrev Ciphertext (q n l : ℕ) := (Fin n → ZMod q) × (Fin l → ZMod q)

/-- A regular secret and Gaussian errors. The scheme draws these for each column of Y and for each ciphertext. -/
def coins (q n w : ℕ) (σ : ℝ) : Law ((Fin n → ZMod q) × (Fin n → ZMod q)) :=
  (regular (ZMod q) n w).prod ((discreteGaussianMod q σ).iid (Fin n))

variable {𝒜 : Attackers} {q n w l K : ℕ} [NeZero q] {σ δ : ℝ}

/-- The encryption of the zero message with the coins `ω`. -/
def encryptZero (ω : (Fin n → ZMod q) × (Fin n → ZMod q)) (k : PublicKey q n l) : Ciphertext q n l :=
  (k.1ᵀ *ᵥ ω.1 + ω.2, fun i => k.2 i ⬝ᵥ ω.1)

theorem enc_zero (k : PublicKey q n l) : (scheme q n w l σ).enc k 0 = (coins q n w σ).map (encryptZero · k) := by
  simp only [scheme, Pi.zero_apply, ZMod.val_zero, mul_zero, Nat.cast_zero, add_zero]; rfl

/-- Given A, the columns of the public key are independent. -/
theorem gen_fst : (scheme q n w l σ).gen.map Prod.fst = (unif (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A =>
    (((coins q n w σ).map fun ω => A *ᵥ ω.1 + ω.2).iid (Fin l)).map (A, ·) := Law.ext' fun φ => by
  simp only [scheme, Law.iid, coins, Law.pi_map, Law.pi_prod, Law.bind_eq, Law.pure_eq, Law.ex_map, Law.ex_bind, Law.ex_pure,
    Law.ex_prod]

variable (two : 2 ≤ K) (hq : q ≤ K) (hn : n ≤ K) (hl : l ≤ K)
  (hard : 𝒜.DecisionHard (regularLWE q n n σ w l) (K ^ 100) δ)
include two hq hn hl hard

/-- Under a uniform public key, the ciphertext is an instance of the hard problem. -/
theorem under_uniform_key :
    𝒜.Indist ((unif (PublicKey q n l)).bind fun k => (coins q n w σ).map fun ω => (k, encryptZero ω k)) (unif _) (K ^ 90) δ := by
  have := (UnarySize.zmod q).len_le.trans hq
  let split : Matrix (Fin n ⊕ Fin l) (Fin n) (ZMod q) ≃ PublicKey q n l :=
    ⟨fun M => (fun i j => M (.inl j) i, fun i => M (.inr i)), fun k => Sum.elim k.1ᵀ k.2,
      fun _ => by ext (_ | _) _ <;> rfl, fun _ => rfl⟩
  let e := split.prodCongr (Equiv.sumArrowEquivProdArrow (Fin n) (Fin l) (ZMod q))
  have input := IsProj.id (α := Matrix (Fin n ⊕ Fin l) (Fin n) (ZMod q) × (Fin n ⊕ Fin l → ZMod q))
  have left := isProj_entry input.fst
  have right (i : Fin n ⊕ Fin l) := (IsProj.apply (δ := fun _ => ZMod q) i).comp input.snd
  have wires : IsProj e :=
    (((isProj_matrix fun i j => left (.inl j) i).prodMk (IsProj.pi fun i => IsProj.pi (left (.inr i)))).prodMk
      ((IsProj.pi fun i => right (.inl i)).prodMk (IsProj.pi fun i => right (.inr i))) :)
  refine (Attackers.Indist.map_proj hard wires (by simp only [len_prod, len_matrix, len_fun]; poly)).congr
    (Law.ext' fun φ => ?_) ((congrArg (Law.map · e) unif_prod_unif).trans (law_bijective e.bijective))
  rw [Law.ex_bind, ← ex_unif_equiv split]
  refine (unif _).ex_congr fun M => (regular _ n w).ex_congr fun x =>
    ((discreteGaussianMod q σ).iid (Fin n)).ex_congr fun err => ?_
  exact congrArg (fun v => φ (split M, (split M).1ᵀ *ᵥ x + err, v)) (funext fun i => add_zero (M (.inr i) ⬝ᵥ x))

/-- One column of the public key is pseudorandom. -/
theorem one_column :
    𝒜.Indist ((unif (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A => ((coins q n w σ).map fun ω => A *ᵥ ω.1 + ω.2).map (A, ·))
      ((unif _).prod (unif _)) (K ^ 80) δ := by
  have := (UnarySize.zmod q).len_le.trans hq
  have wires : IsProj fun p : PublicKey q n l × Ciphertext q n l => (p.1.1ᵀ, p.2.1) :=
    (isProj_matrix fun i j => isProj_entry IsProj.id.fst.fst j i).prodMk IsProj.id.snd.fst
  let flip := (transposeAddEquiv (Fin n) (Fin n) (ZMod q)).toEquiv
  refine ((under_uniform_key two hq hn hl hard).map_proj wires (by simp only [len_prod, len_matrix, len_fun]; poly)).congr
    (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_) <;>
    simp only [Law.ex_map, Law.ex_bind, Law.ex_prod, ex_unif_pair, encryptZero, Law.ex_const]
  · exact ex_unif_equiv flip fun A => (coins q n w σ).ex fun ω => φ (A, A *ᵥ ω.1 + ω.2)
  · exact ex_unif_equiv flip fun A => (unif _).ex fun y => φ (A, y)

/-- So is the whole public key. -/
theorem public_key : 𝒜.Indist ((scheme q n w l σ).gen.map Prod.fst) (unif (PublicKey q n l)) (K ^ 70) (l * δ) := by
  have := (UnarySize.zmod q).len_le.trans hq
  have ring := ringCirc_small q
  have column (ω : (Fin n → ZMod q) × (Fin n → ZMod q)) :
      HasCirc (fun A : Matrix (Fin n) (Fin n) (ZMod q) => A *ᵥ ω.1 + ω.2) (K ^ 30) := by
    have const (v : Fin n → ZMod q) := (IsProj.const (α := Matrix (Fin n) (Fin n) (ZMod q)) v).hasCirc (s := 0)
    exact (ring.addVec (ring.mulVec (f := fun A => A) (IsProj.id.hasCirc (s := 0)) (const ω.1)) (const ω.2)).mono (by poly)
  have columns := Attackers.Indist.iid_given (S' := K ^ 70) (ρ := coins q n w σ) (Fin l) (circuit := column)
    (h := one_column two hq hn hl hard) (g := fun ω (A : Matrix (Fin n) (Fin n) (ZMod q)) => A *ᵥ ω.1 + ω.2)
    (by simp only [len_prod, len_matrix, len_fun]; poly)
  rwa [Fintype.card_fin, ← unif_fun, unif_prod_unif, ← gen_fst] at columns

/-- **The public key and an encryption of zero are jointly pseudorandom.** -/
theorem pseudorandom : 𝒜.Indist ((scheme q n w l σ).view fun _ => 0) (unif _) (K ^ 60) (l * δ + δ) := by
  have := (UnarySize.zmod q).len_le.trans hq
  have ring := ringCirc_small q
  have encrypt (ω : (Fin n → ZMod q) × (Fin n → ZMod q)) :
      HasCirc (fun k : PublicKey q n l => (k, encryptZero ω k)) (K ^ 30) := by
    have x := (IsProj.const (α := PublicKey q n l) ω.1).hasCirc (s := 0)
    have matrix : IsProj fun k : PublicKey q n l => k.1ᵀ := isProj_matrix fun i j => isProj_entry IsProj.id.fst j i
    have column (i : Fin l) : IsProj fun k : PublicKey q n l => k.2 i := (IsProj.apply i).comp IsProj.id.snd
    exact ((IsProj.id.hasCirc (s := 0)).prodMk
      ((ring.addVec (ring.mulVec (matrix.hasCirc (s := 0)) x) ((IsProj.const ω.2).hasCirc (s := 0))).prodMk
        (.pi_const fun i => ring.dotProduct ((column i).hasCirc (s := 0)) x))).mono (by poly)
  have swap (keys : Law (PublicKey q n l)) : ((coins q n w σ).bind fun ω => keys.map fun k => (k, encryptZero ω k))
      = keys.bind fun k => (coins q n w σ).map fun ω => (k, encryptZero ω k) := Law.bind_comm _ _ _
  have replaceKey := (Attackers.Indist.bind (coins q n w σ) fun ω =>
    (public_key two hq hn hl hard).map (S' := K ^ 60) (encrypt ω) (by simp only [len_prod, len_matrix, len_fun]; poly)).congr
    (swap _) (swap _)
  refine (replaceKey.trans ((under_uniform_key two hq hn hl hard).mono (by poly) le_rfl)).congr ?_ rfl
  simp only [Encryption.view, enc_zero]; rfl

end DecodingToLWE.Scheme
