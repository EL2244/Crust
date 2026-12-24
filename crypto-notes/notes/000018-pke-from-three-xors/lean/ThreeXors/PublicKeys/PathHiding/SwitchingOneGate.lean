import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # Switching one gate

Suppose that the masked outer garbling lies in the public string. The inner garblings read the gates below a threshold
from there, and compute the others from the seed of the child. The threshold can move past one gate (`Context.switch`),
because both hidden inputs of the inner circuit give the same garbled gate. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path.Pass.System

variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  {S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ} [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [LinearBits Pc] [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Pd]
  [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ] {s s₀ t T i : ℕ} {ε η : ℝ}
  {Φ : V n → Text × (Group u w → Pc) → Law (View n u w Om Pc Text)}

omit [LinearBits Pc] in
/-- Given the key for the coins punctured at `g`, the coins of the inner garbling at `g` look uniform. -/
private theorem Secure.punc_coin (secure : S.Secure s₀ ε) (small : S.Small T) (le : s + T ≤ s₀) (g : Group u w) :
    (law fun c => (S.punc g c, S.coin (S.leaf c g))) ≈[s, ε + ε] law fun p : V n × Ω => (S.punc g p.1, p.2) := by
  have circ : HasCirc (fun x : KX × V n => (x.1, S.coin x.2)) (0 + T) :=
    IsProj.id.fst.hasCirc.prodMk (small.coin.comp_proj IsProj.id.snd)
  exact ((secure.punc g).map circ (by omega)).trans
    (Indist.law_prod fun c => Indist.map_proj (secure.coin.mono (by omega) le_rfl)
      (f := fun ω => (S.punc g c, ω)) (by fun_prop))

/-- The inner garbling at `g` for the hidden input `h`, next to the key for its coins punctured at `g`. The pads that
`p` selects are `act`, and the others are uniform. -/
private noncomputable def garbled (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) (g : Group u w) (p : Om × Pc)
    (act : Cell Om Pc → Pd) (h : Hidden n u w St KX Pc) : Law (KX × R) :=
  law fun x : (Cell Om Pc → F2 → Pd) × V n =>
    (S.punc g x.2, S.garble (S.coin (S.leaf x.2 g)) h (plant₂ act (bits p) x.1))

omit [LinearBits Pc] in
/-- Two hidden inputs with the same value give indistinguishable inner garblings, even next to the punctured key. -/
private theorem Secure.garbled (secure : S.Secure s₀ ε) (small : S.Small T) (le : s + 2 * T ≤ s₀) (g : Group u w)
    (p : Om × Pc) (act : Cell Om Pc → Pd) {h h' : Hidden n u w St KX Pc}
    (same : choose S.piece h p = choose S.piece h' p) : S.garbled g p act h ≈[s, 5 * ε] S.garbled g p act h' := by
  -- Make the coins of the garbling uniform, change the hidden input, and go back.
  let I (h : Hidden n u w St KX Pc) := law fun x : V n × Ω × (Cell Om Pc → F2 → Pd) =>
    (S.punc g x.1, S.garble x.2.1 h (plant₂ act (bits p) x.2.2))
  have ideal (h) : S.garbled g p act h ≈[s, ε + ε] I h := by
    rw [show I h = _ from (law_equiv ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)) _).symm]
    refine Indist.law_prod fun Z => ?_
    have circ : HasCirc (fun x : KX × Ω => (x.1, S.garble x.2 h (plant₂ act (bits p) Z))) (0 + T) :=
      IsProj.id.fst.hasCirc.prodMk ((small.garble h).comp_proj (f := fun x : KX × Ω => (x.2, _)) (by fun_prop))
    exact (secure.punc_coin small (s := s + T) (by omega) g).map circ (by omega)
  have inner : I h ≈[s, ε] I h' := Indist.law_prod fun c =>
    ((secure.inner h h' p act same).mono (by omega) le_rfl).map_proj (f := fun r => (S.punc g c, r)) (by fun_prop)
  exact (((ideal h).trans inner).trans (ideal h').symm).mono le_rfl (by linarith)

omit [LinearBits Pc] [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Pd]
  [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ] in
/-- Puncturing the key for the coins at `g` and moving the threshold past the gate of `g` changes no output at another
group. -/
private theorem entry_punc {g g' : Group u w} (ne : g' ≠ g) {τ τ' : V (w + 1)}
    (agree : ∀ j : V w, j ≠ g.2 → (num j < num τ ↔ num j < num τ')) (ζ : Seed n u St KX) (c μ : V n)
    (P : Cell Om Pc → F2 → V n × Pd) :
    S.entry g.1 (ζ, S.whole c, μ, τ) g' P = S.entry g.1 (ζ, S.punc g c, μ, τ') g' P := by
  by_cases level : g'.1 = g.1
  · simp [Parts.entry, Parts.hidden, S.value_whole, S.value_punc g c g' ne,
      agree g'.2 fun gate => ne (Prod.ext level gate)]
  · simp [Parts.entry, level]

omit [LinearBits Pc] [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Ω]
  [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ] in
/-- Regroups the coins so that the inner garbling for the child `b` at `g` is drawn last. Nothing else uses its uniform
pads or the unpunctured key for its coins. -/
private theorem bind_garbled {A γ : Type} [Finite A] [Nonempty A] (g : Group u w) (p : Om × Pc) (b : F2)
    (χ : Record n u w St KX) (ζ : Seed n u St KX) (μ : V n) (τ : V (w + 1))
    (act : A → F2 → Cell Om Pc → V n × Pd) (Θ : A → KX → (F2 → Entry n (Cell Om Pc) R Out) → Law γ) :
    ((unif (V n)).bind fun c => (unif (A × (F2 → Cell Om Pc → F2 → V n × Pd))).bind fun q =>
      Θ q.1 (S.punc g c) fun b' => S.entry g.1 (if b' = b then (ζ, S.whole c, μ, τ) else χ) g
        (plant₂ (act q.1 b') (bits p) (q.2 b'))) =
    (unif (A × (F2 → Cell Om Pc → F2 → V n × Pd))).bind fun q =>
      (S.garbled g p (fun c => (act q.1 b c).2) (S.hidden (ζ, 0, μ, τ) g.2)).bind fun x =>
        Θ q.1 x.1 fun b' =>
          if b' = b then (0, x.2, 0) else S.entry g.1 χ g (plant₂ (act q.1 b') (bits p) (q.2 b')) := by
  have pads : (law fun (Z : Cell Om Pc → F2 → V n × Pd) c v => (Z c v).2) = unif _ :=
    law_pi_unif fun _ => law_pi_unif fun _ => law_snd fun y => y
  rw [Law.bind_comm]
  conv_lhs => rw [← (isPart_update b).snd.law_set, law_prod, Law.bind_bind]
  refine Law.bind_congr _ fun q => ?_
  rw [garbled, law_prod, ← pads, law_bind, law_bind, Law.bind_bind]
  refine Law.bind_congr _ fun Z => Law.bind_congr _ fun c => congrArg (Θ _ _) (funext fun b' => ?_)
  by_cases same : b' = b
  · simp [same, Parts.entry, Parts.hidden, S.value_whole, plant₂, apply_ite Prod.snd]
    rfl
  · simp [same]

/-- **One gate can be switched.** In the hybrid `H τ`, the gates below `τ` of the child `b` are read from the public
string. After puncturing, `H j` and `H (j + 1)` differ only in the hidden input of one inner garbling, whose value is
the same in both. -/
theorem Context.switch (ctx : S.Context Φ i t s η) (secure : S.Secure s₀ ε) (small : S.Small T)
    (le : s + t + 10 * T ^ 3 ≤ s₀) (lt : i < 2 ^ u) (b : F2) (χ : Record n u w St KX) (ζ : Seed n u St KX) (μ : V n)
    (e : Group u w → Pc) {j : ℕ} (hj : j < 2 ^ w) :
    let H (τ : ℕ) := (unif (V n)).bind fun c => (unif (V n × Rho)).bind fun r =>
      Φ r.1 (S.obf (body (S.whole r.1) (bin u i) fun b' => if b' = b then (ζ, S.whole c, μ, bin (w + 1) τ) else χ, 0)
        r.2, put e (bin u i) (S.pieces ζ + S.mask μ))
    H j ≈[s, 2 * (η + (T + 3) * ε) + 5 * ε] H (j + 1) := by
  intro H
  let g : Group u w := (bin u i, bin w j)
  let e' := put e g.1 (S.pieces ζ + S.mask μ)
  let p : Om × Pc := (S.wiring g.2, e' g)
  let kids (k : KX) (τ : ℕ) (b' : F2) : Record n u w St KX := if b' = b then (ζ, k, μ, bin (w + 1) τ) else χ
  -- Puncture the key of the node at the group `g` of the gate `j`.
  obtain ⟨Θ, keeps, punc⟩ := ctx.puncture secure small le (g := g) (num_bin lt).ge (bits p)
  have threshold {τ : ℕ} (hτ : τ ≤ 2 ^ w) : num (bin (w + 1) τ) = τ := num_bin (by rw [pow_succ]; omega)
  -- The encoding as a function of the punctured key for the coins and the inner garbling for `b` at `g`.
  let F (q : (V n × (Cell Om Pc → V n)) × (F2 → Cell Om Pc → F2 → V n × Pd)) (x : KX × R) :=
    Θ q.1 ((g.1, kids x.1 j), fun b' => if b' = b then (0, x.2, 0)
      else S.entry g.1 χ g (plant₂ (fun c => S.pad (q.1.2 c) b') (bits p) (q.2 b')), e')
  let P (τ : ℕ) := (unif _).bind fun q =>
    (S.garbled g p (fun c => (S.pad (q.1.2 c) b).2) (S.hidden (ζ, 0, μ, bin (w + 1) τ) g.2)).bind (F q)
  -- For τ = j and τ = j + 1, the hybrid `H τ` is close to `P τ`, where τ matters only in that one garbling.
  have side {τ : ℕ} (hτ : τ ≤ 2 ^ w) (agree : ∀ j', j' ≠ j → (j' < τ ↔ j' < j)) : H τ ≈[s, η + (T + 3) * ε] P τ := by
    have off (c b' g' Z) (ne : g' ≠ g) :
        S.entry g.1 (kids (S.whole c) τ b') g' Z = S.entry g.1 (kids (S.punc g c) j b') g' Z := by
      unfold kids
      split_ifs
      · refine entry_punc ne (fun j' gate => ?_) ..
        rw [threshold hτ, threshold hj.le]
        exact agree _ fun eq => gate ((bin_num j').symm.trans (congrArg (bin w) eq))
      · rfl
    have real := Indist.bind (unif _) fun c =>
      punc g.1 (kids (S.whole c) τ) (kids (S.punc g c) j) e' rfl (off c)
    rwa [bind_garbled g p b χ ζ μ _ (fun q b' c => S.pad (q.2 c) b')
      fun q k y => Θ q ((g.1, kids k j), y, e')] at real
  -- Computing the piece and unmasking the block of the public string give the same value.
  have same : choose S.piece (S.hidden (ζ, 0, μ, bin (w + 1) j) g.2) p =
      choose S.piece (S.hidden (ζ, 0, μ, bin (w + 1) (j + 1)) g.2) p := by
    simp [Parts.hidden, threshold hj.le, threshold hj, g, num_bin hj, choose, p, e', put, pieces, add_assoc,
      LinearBits.add_self]
  have size : s + (t + T) + 2 * T ≤ s₀ := by
    have : T ≤ T ^ 3 := Nat.le_self_pow (by decide) T
    omega
  have keeps' (q) : Keeps (F q) (t + T) :=
    (keeps q.1).comp (t' := 0) (IsProj.hasCirc (by unfold kids; fun_prop))
  -- So the two inner garblings are indistinguishable.
  have switch : P j ≈[s, 5 * ε] P (j + 1) :=
    Indist.bind _ fun q => (secure.garbled small size g p _ same).keeps (keeps' q) le_rfl
  exact (((side hj.le fun _ _ => Iff.rfl).trans switch).trans (side hj fun _ _ => by omega).symm).mono le_rfl
    (by linarith)

end Pke.Path.Pass.System
