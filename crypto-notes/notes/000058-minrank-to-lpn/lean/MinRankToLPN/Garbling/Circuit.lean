import MinRankToLPN.Garbling.Layers

/-!
# The garbled circuit (Sections 12.3 and 12.4)

The circuit decrypts the secrets of the input pads and uses them to cancel their public vectors. On the secret input its weighted sum is
noise, plus a vector `z` if the committed bit is 1. And its vectors look uniform even when that sum is known.
-/

noncomputable section
namespace MinRankToLPN.Garbled
open Complexity Cryptography PlainMinRank Finset Wires

variable {K ι : Type} [Field K] [Algebra F2 K] {D m M k d low high : ℕ}

/-- The two polynomials that come from the commitment. -/
abbrev Transcript (M k : ℕ) : Type := (Str M → Literal M → Str k) × (Str M → F2)

/-- The public vectors `A`, added along the polynomials `u`. -/
def along (A : Literal M → Fin k → Str M → Word K D m) (u : Str M → Literal M → Str k) (y : Str M) : Word K D m :=
  ∑ ℓ, ∑ j, u y ℓ j • A ℓ j y

theorem along_add (A : Literal M → Fin k → Str M → Word K D m) (u u') : along A (u + u') = along A u + along A u' :=
  funext fun _ => by simp only [along, Pi.add_apply, add_smul, sum_add_distrib]

theorem add_along (A A' : Literal M → Fin k → Str M → Word K D m) (u) : along (A + A') u = along A u + along A' u :=
  funext fun _ => by simp only [along, Pi.add_apply, smul_add, sum_add_distrib]

/-- The part of the circuit that depends on the commitment. -/
def committed (A : Literal M → Fin k → Str M → Word K D m) (z : Word K D m) (c : Transcript M k) : Str M → Word K D m :=
  along A c.1 + fun y => c.2 y • z

theorem affine_committed (A : Literal M → Fin k → Str M → Word K D m) (z : Word K D m) : Affine (committed A z) :=
  (AffineIn.refl _).additive (committed A z) fun c c' => funext fun y => by
    simp only [committed, Prod.fst_add, Prod.snd_add, along_add, Pi.add_apply, add_smul]
    exact add_add_add_comm _ _ _ _

theorem affine_committed_vectors (z : Word K D m) (c : Transcript M k) : Affine fun A => committed A z c :=
  ⟨.mk' (along · c.1) fun A A' => add_along A A' c.1, fun y => c.2 y • z, fun _ => rfl⟩

/-- The whole circuit. It is computed without the secret input. -/
def circuit (P : InputPads K D m M k) (G : Layers (Word K D m) ι M) (z : Word K D m) (c : Transcript M k) : Str M → Word K D m :=
  P.sum + along P.vectors (fun _ => P.secret) + committed P.vectors z c + G.sum

/-- The secrets of the literals that are inactive at `x`. -/
def inactive (P : InputPads K D m M k) (x : Str M) (ℓ : Literal M) : Str k := if x ℓ.1 = ℓ.2 then 0 else P.secret ℓ

/-- The circuit uses the inactive secrets only through their ciphertexts. -/
theorem circuit_eq (P : InputPads K D m M k) (G : Layers (Word K D m) ι M) (z) (c : Transcript M k) (x : Str M) :
    circuit P G z c = P.opened x + committed P.vectors z (fun y => c.1 y + inactive P x, c.2) + G.sum := by
  have active : P.opened x = P.sum + along P.vectors ((fun _ => P.secret) + fun _ => inactive P x) := by
    rw [InputPads.opened, add_right_inj]
    funext y
    rw [along, Fintype.sum_prod_type, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (x i) (fun β _ ne => by simp [inactive, ne.symm, ZModModule.add_self]) (by simp)]
    simp [inactive, codeword]
  rw [active, committed, show (fun y => c.1 y + inactive P x) = c.1 + fun _ => inactive P x from rfl, along_add, along_add,
    circuit, committed]
  cancel_pairs

theorem degLE_circuit {P : InputPads K D m M k} {G : Layers (Word K D m) ι M} (z) {c : Transcript M k} (hP : DegLE P.sum low)
    (hA : ∀ ℓ j, DegLE (P.vectors ℓ j) low) (hΔ : DegLE c.1 d) (ht : DegLE c.2 d) (hG : DegLE G.sum high) (le : d + low ≤ high) :
    DegLE (circuit P G z c) high := by
  have sum {F G : Str M → Word K D m} (hF : DegLE F high) (hG : DegLE G high) : DegLE (F + G) high := Submodule.add_mem _ hF hG
  have pads (u : Str M → Literal M → Str k) (hu : DegLE u d) : DegLE (along P.vectors u) high := by
    have term (ℓ j) := (DegLE.smul (degLE_pi.1 (degLE_pi.1 hu ℓ) j) (hA ℓ j)).mono le
    exact (DegLE.sum univ fun ℓ _ => DegLE.sum univ fun j _ => term ℓ j :)
  have switch : DegLE (fun y => c.2 y • z) high := (degLE_smul ht z).mono (by omega)
  unfold circuit committed
  exact sum (sum (sum (hP.mono (by omega)) (pads _ (DegLE.const P.secret))) (sum (pads c.1 hΔ) switch)) hG

/-- **The weighted sum.** Inactive pads are switched off, and the secrets of the active ones are decrypted correctly. -/
theorem circuit_apply {P : InputPads K D m M k} (G : Layers (Word K D m) ι M) (z) {c : Transcript M k} {x : Str M}
    (off : ∀ ℓ j, x ℓ.1 ≠ ℓ.2 → P.vectors ℓ j x = 0) (correct : ∀ i, c.1 x (i, x i) = 0) :
    circuit P G z c x = P.opened x x + c.2 x • z + G.sum x := by
  have : along P.vectors (fun y => c.1 y + inactive P x) x = 0 := sum_eq_zero fun ⟨i, β⟩ _ => sum_eq_zero fun j _ => by
    by_cases e : x i = β
    · subst e
      simp [inactive, correct]
    · rw [off _ _ e, smul_zero]
  simp only [circuit_eq P G z c x, committed, Pi.add_apply, this, zero_add]

variable [Finite K] [Fintype ι] {𝒟 : Tests} {ε₁ ε₂ ε₃ : ℝ}

/-- **The hybrid steps.** Given the secret input and the noise, all public vectors look uniform. -/
theorem vectors_look_uniform {commit : Law (Transcript M k)} {inputs : Law (InputPads K D m M k)}
    {layers : Law (Layers (Word K D m) ι M)} {x : Str M}
    (labels : ∀ c : Literal M → Str k, (∀ i, c (i, x i) = 0) → 𝒟.Near ε₁ (commit.map fun p => (fun y => p.1 y + c, p.2)) commit)
    (pads : ∀ p : Str M → Word K D m, DegLE p low → p x = 0 →
      𝒟.Near ε₂ (inputs.map fun P => (P.vectors, P.opened x + p)) (inputs.map fun P => (P.vectors, P.opened x)))
    (spreads : 𝒟.Near ε₃ (layers.bind fun G => (randomPoly M _ low).map fun U => (G.noise x, G.extra, G.sum + U))
      (layers.bind fun G => (unif _).bind fun θ => (randomPoly M _ high).map fun U => (G.noise x, θ, U))) (z z' : Word K D m) :
    𝒟.Near (ε₁ + ε₂ + ε₃)
      (inputs.bind fun P => commit.bind fun c => layers.map fun G =>
        (Sum.elim (vectors high (circuit P G z c)) G.extra, P.opened x x + z' + G.noise x))
      (inputs.bind fun P => layers.bind fun G => law fun Θ => (Θ, P.opened x x + z' + G.noise x)) := by
  -- Step 1: the inactive labels hide the secrets of the inactive pads.
  have one := Tests.Near.bind inputs fun P _ => (labels (inactive P x) fun i => ite_eq_left rfl).process' layers
    (fun c G => (Sum.elim (vectors high (P.opened x + committed P.vectors z c + G.sum)) G.extra, P.opened x x + z' + G.noise x))
    (by have := affine_committed P.vectors z; affine)
  -- Steps 2 and 3: the inactive pads make the wires of low degree uniform.
  have two := Tests.Near.bind (randomPoly M (Word K D m) low) fun U hU =>
    (pads (U + fun _ => U x) ((degLE_of_mem_support hU).add (DegLE.const _)) (ZModModule.add_self _)).symm.process'
      (commit.prod layers)
      (fun v r => (Sum.elim (vectors high (v.2 + committed v.1 z r.1 + r.2.sum)) r.2.extra, v.2 x + z' + r.2.noise x))
      (fun r => by have := affine_committed_vectors z r.1; affine)
  -- Step 4: the layers do the rest.
  have three := spreads.process (inputs.prod commit) fun r v =>
    (Sum.elim (vectors high (r.1.opened x + committed r.1.vectors z r.2) + vectors high v.2.2) v.2.1, r.1.opened x x + z' + v.1)
  refine ((one.congr ?_ rfl).trans (two.congr (Law.bind_const _ _) (Law.ext' fun φ => ?_))).trans (three.congr rfl ?_)
  · refine inputs.bind_congr fun P => ?_
    rw [Law.map_bind]
    exact commit.bind_congr fun c => layers.map_congr fun G => by rw [circuit_eq P G z c x]
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm (randomPoly M _ low), Pi.add_apply, ZModModule.add_self, add_zero,
      map_add, vectors_const]
    refine Law.ex_congr _ fun P => Law.ex_congr _ fun c => Law.ex_congr _ fun G => Law.ex_congr _ fun U => ?_
    exact congrArg (fun v => φ (Sum.elim v G.extra, P.opened x x + z' + G.noise x)) (by abel)
  · rw [Law.prod_bind]
    refine inputs.bind_congr fun P => (commit.bind_congr fun c => ?_).trans (commit.bind_const _)
    rw [Law.bind_map]
    refine layers.bind_congr fun G => ?_
    have uniform (v : Wire M high → Word K D m) :
        ((unif (ι → Word K D m)).bind fun θ => (randomPoly M _ high).map fun U => Sum.elim (v + vectors high U) θ) = unif _ := by
      rw [unif_fun (_ ⊕ ι), Law.iid, Law.pi_sumElim, ← unif_pi, ← unif_pi, ← law_add_left v, law, ← randomPoly_map_vectors]
      exact Law.bind_comm _ (randomPoly M _ high) _
    exact congrArg (·.map fun Θ => (Θ, P.opened x x + z' + G.noise x)) (uniform _)

end MinRankToLPN.Garbled
