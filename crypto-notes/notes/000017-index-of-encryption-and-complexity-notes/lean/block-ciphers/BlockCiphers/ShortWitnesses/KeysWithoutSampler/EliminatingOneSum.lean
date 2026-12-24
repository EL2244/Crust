import BlockCiphers.ShortWitnesses.KeysWithoutSampler.StepOnPlantedInstances

/-! Given a garbling scheme, `stepsH` proves the step of the reduction that eliminates a sum over ρ bits from the
queried polynomial. It combines two-outcome ciphertexts (locks), their garblings and summation schemes (releases),
and bounds the sizes of all these parts by a fixed power of one parameter. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm

/-- The bound for the step dominates the fifth power of the bound for its parts. -/
theorem le_add_powH {n y e c : ℕ} (h2 : 2 ≤ y) (hc : 5 * e + 2 ≤ c) :
    (n + 2) * (2 * (y ^ e) ^ 5) ≤ (n + y) ^ c :=
  calc _ ≤ (n + y) * (y * (y ^ e) ^ 5) := by gcongr
    _ = (n + y) * y ^ (5 * e + 1) := by ring
    _ ≤ (n + y) * (n + y) ^ (5 * e + 1) := by gcongr; omega
    _ = (n + y) ^ (5 * e + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem stepsH (hg₀ : GarbleStatementH) : StepsStatementH := by
  intro c₁ c₂ c₃
  obtain ⟨c₄, garble⟩ := hg₀
  -- the exponents of y are a (locks), b (garblings) and e (everything)
  obtain ⟨a, ha⟩ : ∃ a, a = (c₃ + 4) * c₁ + c₂ + c₃ + 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + 3) * c₄ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (a + b + 4) * c₃ + a + b := ⟨_, rfl⟩
  refine ⟨5 * e + 2, fun c hc => ?_⟩
  intro k lam s M t h ρ x y g r g' ε sec label release hlam ht hh hx hg hg' K σ _ hσ P hP F n B T w hF sides hB hw hM
  have h2 : 2 ≤ y := sec.two_le.trans hlam
  have up {i j : ℕ} (hij : i ≤ j) : y ^ i ≤ y ^ j := Nat.pow_le_pow_right (by omega) hij
  have one {z i : ℕ} (hz : z ≤ y) (hi : 1 ≤ i) : z ≤ y ^ i := hz.trans (Nat.le_self_pow (by omega) y)
  have two {z z' i : ℕ} (hz : z ≤ y) (hz' : z' ≤ y) (hi : 2 ≤ i) : z * z' ≤ y ^ i :=
    (Nat.mul_le_mul hz hz').trans ((sq y).ge.trans (up hi))
  have hwe : (n + 2) * (2 * (y ^ e) ^ 5) ≤ w := hw ▸ le_add_powH h2 hc
  have top : y ^ e ≤ M := ((Nat.le_self_pow (by decide) _).trans ((Nat.le_mul_of_pos_left _ two_pos).trans
    (Nat.le_mul_of_pos_left _ (by omega)))).trans (hwe.trans hM)
  obtain ⟨A, hA, release⟩ := release ((up (by omega)).trans top)
  -- the lock part
  have hpt : len (σ ⊕ Fin ρ → K) ≤ y ^ 2 := by
    rw [len_fun, K.len_eq, Fintype.card_sum, Fintype.card_fin]
    exact two hσ hh le_rfl
  have hpt' : len (K.pts σ) ≤ y ^ a := by
    rw [len_fun, K.len_eq]
    exact two (by omega) hh (by omega)
  have hS : (len A + len (σ ⊕ Fin ρ → K) + x) ^ c₁ * g * t ≤ y ^ a := by
    have : len A + len (σ ⊕ Fin ρ → K) + x ≤ y ^ (c₃ + 4) := le_pow_add 2 h2 (l := c₃ + 2) (by
      have := hA.trans (up (j := c₃ + 2) (by omega))
      have := hpt.trans (up (j := c₃ + 2) (by omega))
      have := one (i := c₃ + 2) hx (by omega)
      omega)
    exact (mul_le_pow_add (mul_le_pow_add (pow_le_pow_mul this c₁) hg) (one ht le_rfl)).trans (up (by omega))
  choose sg env Cst asm small locks hCst hasm sim using fun i : Idx K => label K σ (Fin ρ) A
    (AddMonoidHom.mk' (bit i) (LinearBits.bit_add i)) _ rfl (hS.trans ((up (by omega)).trans top))
  choose Ω _ _ cst sim using fun i => sim i P hP
  let β (i : Idx K) (z : K.pts σ) (j : Fin ρ → F2) : F2 := bit i (P (Sum.elim z (embed K j)))
  let L (b : F.Node) : Maker lam (Pt' := K.pts (σ ⊕ Fin ρ)) (K := K.str) A P (β b.2) s (g * ε) :=
    { sg := sg b.2, env := env b.2, Cst := Cst b.2, asm := asm b.2, Ω := Ω b.2
      cst := fun ω j => cst b.2 ω (embed K j), sim := fun z => (sim b.2 z).imp fun _ hI j => hI (embed K j) }
  have hL (b : F.Node) : (L b).sg.Small (y ^ a) (y ^ a) g := (small b.2).mono hS hS le_rfl
  have hread (b : F.Node) : Fintype.card (F.Q.Read b.1) ≤ y ^ a := (F.Q.card_read _).trans hpt'
  -- the garbling part
  obtain ⟨W, hW'⟩ : ∃ W, W = (8 * y ^ a) ^ c₄ := ⟨_, rfl⟩
  have hW : W ≤ y ^ b := hW' ▸ hb ▸ pow_le_pow_mul (le_pow_add 3 h2 le_rfl) c₄
  have Gb (q : F.Node) := (hW' ▸ garble (X := 8 * y ^ a) sec
    (fun p : (L q).Cst × (F.Q.Read q.1 → F2) => (L q).asm (p.1, F.Q.assemble q.1 p.2))
    (((hasm q.2).comp_proj (IsProj.id.fst.prodMk ((F.Q.isProj_assemble _).comp IsProj.id.snd))).mono hS)
    (by linarith [(hCst q.2).trans hS, hread q, (hL q).len_T, one (i := a) hlam (by omega), one (i := a) ht (by omega)])
    (hW' ▸ hW.trans ((up (by omega)).trans top))).some
  -- the release part
  have hN : ((y ^ a + 2) * (W + 2) + y) ^ c₃ ≤ y ^ e := by
    have h₁ : y ^ a + 2 ≤ y ^ (a + 1) := add_le_pow_succ h2 le_rfl (one h2 le_rfl) (by omega)
    have h₂ : W + 2 ≤ y ^ (b + 2) := le_pow_add 2 h2 (by have := Nat.one_le_pow b y (by omega); omega)
    refine (pow_le_pow_mul (add_le_pow_succ h2 (mul_le_pow_add h₁ h₂) (one le_rfl le_rfl) (by omega)) c₃).trans (up ?_)
    rw [he, show a + 1 + (b + 2) + 1 = a + b + 4 by omega]
    omega
  choose R hR using fun q => release _ (hN.trans top) _ g ((L q).small_garbledH (Gb q) (hL q) (hread q))
  have err {z : ℕ} (hz : z ≤ y ^ e) : z * ε ≤ (y ^ e : ℕ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hz) sec.nonneg
  have := sec.nonneg
  obtain ⟨F', ι, hF', rest⟩ := Frame.PartsH.step (F := F) ⟨L, Gb, R⟩ sec
    (P₀ := fun z => ∑ j : Fin ρ → F2, P (Sum.elim z (embed K j))) (fun i z => (bit_sum _ _ i).symm) sides
    (fun b => locks b.2) hF
    (by rw [Fintype.card_prod, card_idx, K.len_eq]; exact two (hF.card_Q.trans hB) hh (by omega))
    (hpt'.trans (up (by omega))) (fun q => (hR q).mono hN le_rfl) (hW.trans (up (by omega)))
    (one hlam (by omega)) (one ht (by omega)) (by positivity) (by positivity) (err (hg.trans (up (by omega))))
    (err (hW.trans (up (by omega)))) (err hN) hwe hM
  refine ⟨F', ι, ⟨hF'.card_X.trans ?_, hF'.card_Q.trans ?_, hF'.len_D, hF'.circ⟩, rest⟩
  · rw [← pow_mul]
    exact Nat.add_le_add_left (up (by omega)) n
  · rw [K.len_eq, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right B hg'

end Pke.Kdm
