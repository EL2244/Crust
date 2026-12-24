import DecodingToLWE.LongLists.BatchEncryption.TwoLayers
import DecodingToLWE.LongLists.BatchEncryption.Votes

/-! # A key that lists the positions of the errors (Lemma 9.2, Step 2)

With polylogarithmically many errors the key may simply describe the sparse secret of an LPN instance, one block in each
segment. The first layer is then ordinary encryption with LPN: each bit of the message is added to a set `I` of samples. To add
a linear function of the secret to a sample, subtract its coefficients from the row. -/

noncomputable section
namespace DecodingToLWE.ErrorPositions
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {g n : ℕ} {Z Seg I : Type} [Fintype Z] [Fintype I] (code : Seg → Z → 𝔽) (β : Law 𝔽)

variable (g n Z I) in
/-- A ciphertext has a sample for each repetition of each bit of the message. -/
abbrev Text := Samples 𝔽 (Fin g × Fin n × I) (Fin g × Z)

/-- The LPN secret that the key `x` describes. -/
def secret (x : Fin g → Seg) : Fin g × Z → 𝔽 := fun c => code (x c.1) c.2

variable (I) in
/-- LPN samples with that secret, to which the bits of `κ` are added. -/
def enc (x : Fin g → Seg) (κ : Fin g → Fin n → 𝔽) : Law (Text g n Z I) :=
  lpnSamples β (fun _ => False) (fun _ => secret code x) fun i => κ i.1 i.2.1

/-- For each sample, the coefficients of the linear function `h` of its own segment. -/
def coefficients (h : Z → Fin n → 𝔽) : Matrix (Fin g × Fin n × I) (Fin g × Z) 𝔽 :=
  of fun i c => if c.1 = i.1 then h c.2 i.2.1 else 0

theorem shift_enc (x : Fin g → Seg) (h : Z → Fin n → 𝔽) (κ : Fin g → Fin n → 𝔽) :
    (· + ((-coefficients h, fun i => κ i.1 i.2.1) : Text g n Z I)) <$> enc I code β x 0 =
      enc I code β x (κ + fun j => ∑ z, code (x j) z • h z) := ext_ex fun f => by
  simp only [enc, lpnSamples, joint, withNoise, ex_map, ex_bind, ex_pure]
  rw [← ex_unif_add (coefficients h)]
  refine ex_congr fun A => ex_congr fun e => congrArg f (Prod.ext (add_neg_cancel_right _ _) (funext fun i => ?_))
  have linear : (A + coefficients h : Matrix _ _ 𝔽) i ⬝ᵥ secret code x =
      A i ⬝ᵥ secret code x + ∑ z, code (x i.1) z * h z i.2.1 := by
    refine (add_dotProduct (A i) (coefficients h i) _).trans (congrArg _ ?_)
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i.1] <;> simp +contextual [coefficients, secret, mul_comm]
  simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linear]
  ring

/-- If the secret of the key is dense in `σ`, and LPN is hard with a secret from `σ`, then an encryption of zero is dense in a
pseudorandom law. -/
theorem pseudorandom [Subroutines] {key : Law (Fin g → Seg)} {σ : Law (Fin g × Z → 𝔽)} {γ : ℝ} {L : ℕ}
    (dense : DenseIn γ (secret code <$> key) σ)
    (lpn : ProgramHard (noisyEquations (unif (Matrix (Fin g × Fin n × I) (Fin g × Z) 𝔽)) σ (iid β _)).adv L) :
    Pseudodense γ (key >>= (enc I code β · 0)) (unif (Text g n Z I)) L := by
  refine ⟨σ >>= fun s => lpnSamples β (fun _ => False) (fun _ => s) fun _ => 0, ?_,
    Alike.congr lpn (ext_ex fun f => ?_) joint_unif⟩
  · simpa only [bind_map_left, enc, Pi.zero_apply] using
      dense.bind fun s => lpnSamples β (fun _ : Fin g × Fin n × I => False) (fun _ => s) fun _ => 0
  · simp only [lpnSamples, joint, withNoise, ite_false, add_zero, ex_map, ex_bind, ex_pure]
    exact ex_comm _ _ _

/-- **The first layer under Polylog-Decoding.** To decrypt, subtract the contribution of the secret from the samples, and vote. -/
def firstLayer [Subroutines] [Fintype Seg] {key : Law (Fin g → Seg)} {σ : Law (Fin g × Z → 𝔽)} {vote : (I → 𝔽) → 𝔽} {p δ : ℝ}
    {k depth z L : ℕ} (injective : Function.Injective code) (dense : DenseIn (1 / 2) (secret code <$> key) σ)
    (lpn : ProgramHard (noisyEquations (unif (Matrix (Fin g × Fin n × I) (Fin g × Z) 𝔽)) σ (iid (sparseEntry 𝔽 p) _)).adv L)
    (votes : Votes vote (k + k) p δ) (sure : δ ≤ 2⁻¹ ^ 2 ^ k ∧ g * n * 5 ≤ 2 ^ 2 ^ k) (dimension : #(Fin g × Z) ≤ 2 ^ k)
    (deep : 7 * k + 2 ≤ depth) (values : #Seg ≤ z ^ 20) (sizes : 2 ≤ z ∧ g ≤ z ∧ n ≤ z ∧ #Z ≤ z ∧ #I ≤ z ^ 4) :
    FirstLayer g n depth (z ^ 20) L where
  Seg := Seg
  Z := Z
  Ct := Text g n Z I
  key := key
  enc := enc I code (sparseEntry 𝔽 p)
  dec ct x j m := vote fun i => ct.2 (j, m, i) - ct.1 (j, m, i) ⬝ᵥ secret code x
  code := code
  shift h κ := (-coefficients h, fun i => κ i.1 i.2.1)
  code_injective := injective
  shift_enc := shift_enc code _
  short := by obtain ⟨_, _, _, _, _⟩ := sizes; exact ⟨values, by poly⟩
  adds B _ := by
    obtain ⟨_, _, _, _, _⟩ := sizes
    have matrices : Adds (Matrix (Fin g × Fin n × I) (Fin g × Z) 𝔽) B _ := (Adds.vec B 𝔽 (Fin g × Z)).array (Fin g × Fin n × I)
    exact (matrices.prod (Adds.vec B 𝔽 _)).le (by poly)
  shallow j m := (votes.shallow_decrypt (e := 0) (row := fun i (ct : Text g n Z I) _ => ct.1 (j, m, i))
    (s := fun _ => secret code)
    (fun i => .leaf j (fun _ (ct : Text g n Z I) => ct.2 (j, m, i)) fun _ => .of_wire Fn.id.snd.get)
    (fun i c => .leaf j (fun _ (ct : Text g n Z I) => ct.1 (j, m, i) c) fun _ => .of_wire Fn.id.fst.entry)
    (fun c => .leaf c.1 (fun v _ => code v c.2) fun _ => .const _) dimension).le (by omega)
  correct x κ := le_trans (by norm_num) <| pr_all_right (z := 2 ^ k)
    (fun j m => (votes.pr_wrong (fun _ : Fin g × Fin n × I => False) (fun _ => secret code x) (fun i => κ i.1 i.2.1)
      (fun i => (j, m, i)) (fun _ _ e => congrArg (·.2.2) e) (secret code x) (κ j m)
      fun _ => ⟨not_false, rfl, rfl⟩).trans_le sure.1)
    (by simpa only [Fintype.card_fin] using sure.2)
  pseudorandom := pseudorandom code _ dense lpn

end DecodingToLWE.ErrorPositions
