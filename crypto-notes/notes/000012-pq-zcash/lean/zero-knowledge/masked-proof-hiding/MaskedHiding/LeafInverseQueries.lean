import MaskedHiding.LeafChainTheorems
import MaskedHiding.InverseQueryLongCoins
import MaskedHiding.InverseQueryTrueCoins
import MaskedHiding.TrueCoinLifting
/-! Theorem 14(c) for the written-out wallet proof on the chain. -/
open Finset Classical
set_option exponentiation.threshold 2000
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds
variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra F L]
  [Algebra (ZMod 2) K] [Finite F] [Finite L] [Finite K] [IsScalarTower (ZMod 2) F K]
  {X P0 Rd Un Co M T Nn Sn St Wd Dg Rc J Sp B Rq' NS NF Wd' Dg' Tag : Type} [Fintype T] [LinearOrder Nn] [Fintype J]
  [Finite Dg] [Fintype B] [Finite NS] [Finite NF] [Finite Wd'] [Nonempty Wd'] [Finite Dg'] [Finite X] [Finite Tag]
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Rd] [Nonempty Rd] [Finite Un] [Nonempty Un]
  [LinearOrder (Pts ((Wd' × Wd' × Dg' × Tag) ⊕ P0) St Wd Sn Nn)]
  {P : X → Prog F K} {st : X → Fin 8 → K}
  {Z : (P0 → Rd × Un) → ∀ x, Sched (P x) L J Co M T Nn Sn St (Fin 5 → K)}
  {c : (P0 → Rd × Un) → X → Chunk (Rd × Un) Co Nn Sn St Sp}
  {Hs : (P0 → Rd × Un) → ∀ x, Hsh (LMsg (P x) L M J × Sp) (Rd × Un) Nn St Wd J (LeafRounds.Col (P x).shape F L K) (Fin 5 → K) Dg Rc}

variable (Rd Un Nn Sn St Wd Wd' Dg' Tag P0) in
/-- the sizes of SHAKE128: 1024 bits of a state are read and 576 are not -/
structure SpongeSizes : Prop where
  rd : Nat.card Rd = 2 ^ 1024
  un : Nat.card Un = 2 ^ 576
  word : Nat.card Wd' = 2 ^ 256
  dg : Nat.card Dg' ≤ 2 ^ 256
  tag : Nat.card Tag ≤ 2 ^ 16
  st : Nat.card St ≤ 2 ^ 256
  sn : Nat.card Sn ≤ 2 ^ 64
  nn : Nat.card Nn ≤ 2 ^ 32
  pts : Nat.card (Pts ((Wd' × Wd' × Dg' × Tag) ⊕ P0) St Wd Sn Nn) ≤ 2 ^ 1336

/-- All formats encode (e₂, e₁, e₃) alike and pass the same answers at the step, at least 2^1592 of them. -/
theorem inverse_leaf_chain {n N d T' C' Tq C : ℕ} (h : LeafC P st Z c Hs n) (z : SpongeSizes P0 Rd Un Nn Sn St Wd Wd' Dg' Tag)
    (enc : K × K × K ↪ Wd) (he : ∀ H0 x, (c H0 x).Alone (Hs H0 x) (c H0 x).s fun m => enc (m.elim Prod.snd 0))
    (ps : Rd × Un → Prop) (hps : ∀ H0 x, (leafC P st Z c H0 x).ps = ps) (many : 2 ^ 1592 ≤ Nat.card {y // ps y})
    (hu : Nat.card (NS ⊕ NF) ≤ N) (hd : 0 < d ∧ d ≤ max T' 1) :
    let R := fun x (u : (P x).Tb) => (P x).Valid (st x) ((P x).wit u)
    let I := leafC P st Z c
    ∀ cut, (∀ H0, Cut (D := (Tag → Rd) × Unit) (I H0) cut) → ∀ (𝒜 ψ name o inp dg),
    let g : IRom B _ _ (Pts P0 St Wd Sn Nn) Rd Un Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg' Tag :=
      ⟨𝒜, ψ, fun H => ext (whole H), name, o, inp, dg, attH R I Hs cut⟩
    let up : ℝ := Nat.card (NS ⊕ NF) * (1 / 2 ^ 256)
    let up' : ℝ := up + N * (1 / 2 ^ 559)
    let δ : ℝ := 1 / 2 ^ 384
    ‖ψ‖ = 1 → 𝒜.Total d T' C' N → 𝒜.Early Tq C 0 0 →
    |g.real - (unif _).E fun H => 𝒜.win (fun t => rdI H t.1) (replay g.seeded.tri inp
        (simH R (fun H => I fun p => H (.inr p)) (fun H => Hs fun p => H (.inr p)) H)) (fun _ => none, []) ψ|
      ≤ 2 * √(d * (T' * up')) + (C' * up' + N * up) + g.seeded.col + √(2 * (N * (n * δ)))
        + (8 * √(d * Tq * N * δ) + 5 * (Tq + C + 2 * N) * N * δ + N * (1 / 2 ^ 264) + (T' + C') * N * (1 / 2 ^ 790)) := by
  intro R I cut hc 𝒜 ψ name o inp dg g up up' δ a b e
  have u : ∀ H0, under R I H0 = I H0 := fun _ => rfl
  have k := sim_formats_long_whole (m := fun _ => 1 / 2 ^ 640) (e := n * δ) (δ := δ) R I Hs (fun H0 => by rw [u]; exact hc H0)
    (fun H0 x => by rw [u]; exact (leaf_chain_premises h H0 x).1) (by positivity) (fun _ => n_delta h.hD h.hn) (by positivity)
    (fun H0 x => by rw [u]; exact (leaf_chain_premises h H0 x).2.2) ps hps hd.1 (· ∈ Set.range enc)
    (fun H0 x T d ms o l => by
      obtain _ | ⟨m, ms⟩ := ms; · cases l
      rw [(he H0 x).2 T d m ms o (Nat.succ.inj l)]; exact ⟨_, rfl⟩) 𝒜 ψ name o inp dg a b e
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := numbersBackward
  have cv : (Nat.card (Rd × Un) : ℝ) = 2 ^ 1600 := by rw [Nat.card_prod, z.rd, z.un, ← pow_add]; norm_num
  have nn : (Nat.card Nn : ℝ) ≤ 2 ^ 32 := by exact_mod_cast z.nn
  have mu : (Nat.card {y // ps y} : ℝ)⁻¹ ≤ 1 / 2 ^ 1592 := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast many)
  have ws : (Nat.card {x : St × Wd × Sn // x.2.1 ∈ Set.range enc} : ℝ) ≤ 2 ^ 256 * 2 ^ 384 * 2 ^ 64 := by
    have := Nat.card_le_card_of_surjective (fun y : St × (K × K × K) × Sn => (⟨(y.1, enc y.2.1, y.2.2), _, rfl⟩ : {x : St × Wd × Sn // x.2.1 ∈ Set.range enc}))
      fun ⟨⟨s, _, t⟩, w, e⟩ => ⟨(s, w, t), by cases e; rfl⟩
    simp only [Nat.card_prod, h.hK] at this
    have := this.trans (Nat.mul_le_mul z.st (Nat.mul_le_mul_left _ z.sn))
    exact (Nat.cast_le.mpr this).trans (by norm_num)
  have p : (Nat.card (NS ⊕ NF) : ℝ) * (Nat.card Wd' : ℝ)⁻¹ + (N * (Nat.card Tag * (Nat.card Un : ℝ)⁻¹)
      + Nat.card (((NS ⊕ NF) × Wd' × Dg') × Tag) * ((Nat.card Rd : ℝ)⁻¹ * (Nat.card Un : ℝ)⁻¹)) ≤ up' := by
    have t : (Nat.card Tag : ℝ) ≤ 2 ^ 16 := by exact_mod_cast z.tag
    have t' : (Nat.card Dg' : ℝ) ≤ 2 ^ 256 := by exact_mod_cast z.dg
    refine add_le_add (le_of_eq (by rw [z.word, Nat.cast_pow, Nat.cast_ofNat, ← one_div])) (le_trans ?_ ((numbersBackward_masks (Nat.card (NS ⊕ NF)) N (by exact_mod_cast hu) (by positivity)).trans (le_of_eq (by rw [one_div]))))
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, z.word, z.rd, z.un]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  have w : (Nat.card (NS ⊕ NF) : ℝ) * (Nat.card Wd' : ℝ)⁻¹ = up := by rw [z.word, Nat.cast_pow, Nat.cast_ofNat, ← one_div]
  have t := tail_closed (N := N) (d := d) (T := Tq) (C := C) (T' := T') (C' := C') (δ := δ) (κ := 1 / 2 ^ 790) (l := Nat.card Nn)
    (ξ := Nat.card {x : St × Wd × Sn // x.2.1 ∈ Set.range enc} * (Nat.card Nn * (Nat.card (Rd × Un) : ℝ)⁻¹)) (μ := (Nat.card {y // ps y} : ℝ)⁻¹)
    (ζ := Nat.card (Pts ((Wd' × Wd' × Dg' × Tag) ⊕ P0) St Wd Sn Nn) * (Nat.card (Rd × Un) : ℝ)⁻¹) (by positivity)
    (le_trans (by rw [cv, div_eq_mul_inv]; gcongr) n1) n2 (le_trans (by gcongr) n3) (by positivity) (mu.trans n4) (le_trans (by gcongr) n5) hd.2
  have s : (Nat.card (Pts ((Wd' × Wd' × Dg' × Tag) ⊕ P0) St Wd Sn Nn) : ℝ) * (Nat.card (Rd × Un) : ℝ)⁻¹ ≤ 1 / 2 ^ 264 := by
    rw [cv, ← n6, div_eq_mul_inv]; gcongr; exact_mod_cast z.pts
  refine k.trans ?_
  rw [add_assoc (√_), ← add_assoc _ (√_)]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ (add_le_add ?_ (le_of_eq (by rw [w])))) le_rfl) le_rfl) (t.trans ?_) <;> gcongr
end MaskedHiding.HidingStatements
