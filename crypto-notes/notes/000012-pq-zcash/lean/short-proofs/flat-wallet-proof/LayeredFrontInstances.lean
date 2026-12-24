import KeccakCircuitInhabited
import SelectedRowShapeTheorems
import Words.Chi

/-! The hypotheses of the layered front end and the data of its two back ends, met over fixed fields. -/
open Finset Module
namespace SampledLists.LayeredInstances
open BuiltInstances MaskedFront Pt Fold PinProtocolCounts
abbrev F32 := GaloisField 2 32
abbrev K128 := FiniteField.Extension F32 2 4
noncomputable instance : Fintype F32 := Fintype.ofFinite _
noncomputable instance : Fintype K128 := Fintype.ofFinite _
theorem hF : finrank Z2 F32 = 32 := GaloisField.finrank 2 (by norm_num)
theorem hK : finrank F32 K128 = 4 := FiniteField.finrank_extension ..
abbrev Gk := GK (Fin 320) Unit
abbrev Ck (l : ℕ) := Circ K128 Gk (Fin 3) Unit (Fin (finrank Z2 K128)) l 5
variable (L : Sta (Fin 320) ≃ₗ[Z2] Sta (Fin 320)) (rc : ℕ → Sta (Fin 320)) (l : ℕ)
/-- two views of the first call: its spare bit and its first input bit -/
noncomputable def views (w : Fin 3) (c : Cube l) : Dual K128 (Gk → K128) :=
  if c = fun _ => false then .proj (if w = 0 then .inr () else .inl (0, 0, 0)) else 0
/-- the wires that store five given states and a spare bit -/
def store (σ : Fin 5 → Sta (Fin 320)) (z : Z2) : Gk → Z2 :=
  Sum.elim (fun g => pad5 (fun i => σ g.1 (g.2.1, i)) g.2.2) fun _ => z
lemma st_store (σ z s) : st s (store σ z) = σ s := funext fun q => by simp [st, store, pad5, c5, LinearMap.funLeft]
/-- three states, with the second and third stored again for the segments that run backwards -/
def tied (σ : Fin 3 → Sta (Fin 320)) : Z2 → Gk → Z2 := store ![σ 0, σ 1, σ 2, σ 1 + rc 8, σ 2 + rc 17]
/-- six layers of Keccak's form, and a toy program whose one row is the product of the two views -/
def IsKeccak (C : Ck l) : Prop :=
  (∃ pl : ∀ i, PK (Fin 320) i ↪ Cube 10 × Fin 5, ∀ i, C.Γ i = kec L rc i _ _ (pl i)) ∧ C.M = views l ∧
    (C.c0 = fun _ => store ![0, 0, 0, rc 8, rc 17] 0) ∧ (∀ i, C.row i = some 2) ∧ ∀ b, C.val b 2 = C.val b 0 * C.val b 1
/-- a backward segment that starts nine rounds after a forward one meets it -/
lemma meets {pl : ∀ i, PK (Fin 320) i ↪ Cube 10 × Fin 5} {w : ℕ → Gk → Z2}
    (hw : ∀ i, w (i + 1) = (kec L rc i _ _ (pl i)).ev 1 (w i)) (s : Fin 5) (a : Sta (Fin 320)) (hs : ¬ s.1 < 3)
    (e : st s (w 0) = rnds L rc (9 * (s - 3) + 6) 3 a + rc (9 * (s - 3) + 8)) : a = L.symm (st s (w 6)) := by
  rw [bwd L rc hw hs (i := 4) rfl, bwd L rc hw hs (i := 2) rfl, bwd L rc hw hs (i := 0) rfl, e]
  simp only [cst, hs, ite_false, ite_true, map_add, Nat.reduceAdd, Nat.reduceEqDiff, or_false, or_true,
    OfNat.ofNat_ne_zero, L.symm_apply_apply, add_zero, zero_add, true_or]
  rw [rnd_iff, eq_comm, rnd_iff, eq_comm, rnd_iff]
  rfl

/-- All hypotheses of layered_front hold for such a circuit on every input. The relation holds for all input
states, with the states after 9 and 18 rounds. It fails once by the row alone and once by the junctions alone.
On three states stored with their copies it forces the two later states; with free copies it holds for any three states. -/
theorem keccak_front : ∃ C : Ck l, IsKeccak L rc l C ∧
    (∀ b, let x := fun i c => upb K128 (C.bw b i c)
      (∀ i < 5 + 1, (C.lay i).True C.p (C.val b) (x (i + 1)) (x i) ∧ 2 ≤ (C.lay i).e) ∧ 3 ≤ (C.lay 5).e ∧
      (∀ w ∈ C.top.pulls, IsSum C.p (C.val b) w) ∧ (∀ w ∈ C.top.Vo, C.val b w = ∑ c, C.top.Mo w c (x (5 + 1) c)) ∧
      sups C.p C.lay (5 + 1) (C.top.sup C.p) = (∅, ∅)) ∧
    (∀ a : Cube l → Sta (Fin 320), C.Rel fun c => tied rc ![a c, rnds L rc 0 9 (a c), rnds L rc 0 18 (a c)] 0) ∧
    (∃ b, (∀ c j i, C.je j i (C.bw b 6 c) = 0) ∧ ¬ C.Rel b) ∧
    (∃ σ, (∀ i w, C.row i = some w → C.val (fun _ => tied rc σ 0) w = 0) ∧ ¬ C.Rel fun _ => tied rc σ 0) ∧
    (∀ (σ : Cube l → Fin 3 → Sta (Fin 320)) (z : Cube l → Z2), let b := fun c => tied rc (σ c) (z c)
      C.Rel b → ∀ c, σ c 1 = rnds L rc 0 9 (σ c 0) ∧ σ c 2 = rnds L rc 0 18 (σ c 0) ∧
        st 2 (C.bw b 6 c) = rnds L rc 0 24 (σ c 0)) ∧
    ∀ a w1 w2, C.Rel fun _ => store ![a, w1, w2, rnds L rc 0 9 a + rc 8, rnds L rc 9 9 w1 + rc 17] 0 := by
  obtain ⟨C, pl, ix, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    circ_ex (Zz := Unit) (rankK hF hK) (Fintype.card_fin 320) L rc l (views l)
      fun _ => store ![0, 0, 0, rc 8, rc 17] 0
  have v : ∀ (σ : Cube l → _) z, C.val (fun c => store (σ c) z) 2 = algebraMap Z2 K128 (z * σ (fun _ => false) 0 (0, 0)) :=
      fun σ z => by
    rw [h6, h9 _ 0 (by decide), h9 _ 1 (by decide)]
    simp only [views, DFunLike.ite_apply, LinearMap.zero_apply, sum_ite_eq', mem_univ, ite_true]
    simp [upb, store, pad5]
  have r : ∀ (σ : Cube l → _) i w, C.row i = some w → C.val (fun c => store (σ c) 0) w = 0 := fun σ i w e => by
    rw [← Option.some.inj ((h8 i).symm.trans e), v, zero_mul, map_zero]
  have j : ∀ (a : Cube l → _) z c j i,
      C.je j i (C.bw (fun c => tied rc ![a c, rnds L rc 0 9 (a c), rnds L rc 0 18 (a c)] z) 6 c) = 0 := fun a z c => by
    let σ : Cube l → Fin 5 → Sta (Fin 320) := fun c =>
      ![a c, rnds L rc 0 9 (a c), rnds L rc 0 18 (a c), rnds L rc 0 9 (a c) + rc 8, rnds L rc 0 18 (a c) + rc 17]
    have k3 : st 3 (store (σ c) z) = st 1 (store (σ c) z) + rc 8 := by simp only [st_store]; rfl
    have k4 : st 4 (store (σ c) z) = st 2 (store (σ c) z) + rc 17 := by simp only [st_store]; rfl
    have k2 : st 2 (store (σ c) z) = rnds L rc 0 18 (st 0 (store (σ c) z)) := by simp only [st_store]; rfl
    exact (circ_kec L rc C h1 ix h2 h3 (fun c => store (σ c) z) c (h4 c) k3 k4).2
      ⟨by simp only [st_store]; rfl, k2, (back_segment_rounds L rc (w := fun i => C.bw (fun c => store (σ c) z) i c)
        (fun i => by rw [← h1, ← h4 c]; rfl) k3 k4).2 k2⟩
  refine ⟨C, ⟨⟨pl, h1⟩, h5, h7, h8, h6⟩, fun b => ⟨fun i _ => ⟨C.lay_true b i, by simp only [Circ.lay]; split_ifs <;> omega⟩,
    by simp [Circ.lay], fun _ => C.sums b, fun _ => C.vws b, C.sched⟩, fun a => ⟨r _, j a 0⟩, ?_, ?_, fun σ z => ?_,
    fun a w1 w2 => ⟨r _, fun c j i => ?_⟩⟩
  · exact ⟨_, j 1 1, fun R => by simpa [tied, v] using R.1 (fun _ => false) 2 (h8 _)⟩
  · let a := rnds L rc 0 9 0 + 1
    let σ : Fin 5 → Sta (Fin 320) := ![0, a, 0, a + rc 8, 0 + rc 17]
    refine ⟨![0, a, 0], r fun _ => σ, fun r => ?_⟩
    have := ((circ_kec L rc C h1 ix h2 h3 (fun _ => store σ 0) (fun _ => false) (h4 _) (by simp only [st_store]; rfl)
      (by simp only [st_store]; rfl)).1 (r.2 _)).1
    simp only [st_store] at this
    exact one_ne_zero (add_eq_left.1 (this : rnds L rc 0 9 0 + 1 = rnds L rc 0 9 0))
  · intro b R c
    have := (circ_kec L rc C h1 ix h2 h3 b c (h4 c) (by simp only [b, tied, st_store]; rfl)
      (by simp only [b, tied, st_store]; rfl)).1 (R.2 c)
    simp only [b, tied, st_store] at this ⊢
    exact this
  · let σ : Fin 5 → Sta (Fin 320) := ![a, w1, w2, rnds L rc 0 9 a + rc 8, rnds L rc 9 9 w1 + rc 17]
    let w := fun i => C.bw (fun _ => store σ 0) i c
    have hw : ∀ i, w (i + 1) = (kec L rc i _ _ (pl i)).ev 1 (w i) := fun i => by rw [← h1, ← h4 c]; rfl
    have w0 : ∀ s, st s (w 0) = σ s := st_store σ 0
    have e3 := meets L rc hw 3 (st 0 (w 6)) (by decide) (by rw [fwd L rc hw (s := 0) (by decide) 6, w0, w0]; rfl)
    have e4 := meets L rc hw 4 (st 1 (w 6)) (by decide) (by rw [fwd L rc hw (s := 1) (by decide) 6, w0, w0]; rfl)
    rw [h3]
    rcases ix j i with _ | ⟨_ | _, q⟩
    · rfl
    · exact sub_eq_zero.2 (congrFun e3 q)
    · exact sub_eq_zero.2 (congrFun e4 q)

/-- All hypotheses of layered_front_k hold at the shape of dimension 448: 184 rows, 121 samples,
agreement 625, seven queries among 20,971,520 points, and 128 calls of three committed states each. The
relation forces the two later states of every call, holds on some committed bits for all input states, and fails on
others. The toy program does not read the outputs. -/
theorem keccak_format : ∃ C : Ck 7, IsKeccak L rc 7 C ∧
    ∃ (cell : Cube 7 → Gk → Option (Fin 184 × Fin (2 ^ 4) × Fin (27 + 1) × Fin 32)) (e : Basis (Fin 32) Z2 F32) (ξ : (Fin 121 → K128 × K128) → Fin 121 → K128)
      (φ : (Fin 121 → K128 × K128) → Fin 121 → Fin 184 → K128) (τ : K128 →+ Z2) (Dom : Finset F32),
      Dom.card = 20971520 ∧
      let D := kd (lr := 8) hF e (by norm_num) (fun _ : Unit => C) cell ξ φ (Zk τ) (Fin.elim0 : Fin 0 → _)
        fun Q : powersetCard 7 Dom => Q.1
      (∃ Φ : Fmt D 5, Φ.Ls () = C.lay ∧ (∀ B, Φ.Rel () B ↔ C.Rel (rowb (fun _ : Unit => C) cell () B)) ∧
        (∀ B, let b := rowb (fun _ : Unit => C) cell () B
          Φ.Rel () B → ∀ c, st 1 (b c) = rnds L rc 0 9 (st 0 (b c)) ∧ st 2 (b c) = rnds L rc 0 18 (st 0 (b c)) ∧
            st 2 (C.bw b 6 c) = rnds L rc 0 24 (st 0 (b c))) ∧
        (∀ a : Cube 7 → Sta (Fin 320), ∃ B, (∀ c, st 0 (rowb (fun _ : Unit => C) cell () B c) = a c) ∧ Φ.Rel () B) ∧ ∃ B, ¬ Φ.Rel () B) ∧
      1 / (Fintype.card K128 : ℚ) ≤ D.ε1 ∧ 2 / (Fintype.card K128 : ℚ) ≤ D.ε2 ∧
      (∀ (x : Fin 20971520 → F32) v, PinOK (Fin 2 → F32) D.P0.ξ D.P0.φ x v 447 625 4 1 (1 / 2 ^ 123) (1 / 2 ^ 118)) ∧
      (∀ ζ ∈ D.P0.Zs, Gen F32 ζ 4) ∧ D.P0.Zs.card = 2 ^ 127 ∧
      ∀ A : Finset F32, A.card < 625 →
        UniformProbability.Pr (fun q => D.P0.pos q ⊆ A) ≤ ((625 - 1).choose 7 : ℚ) / Dom.card.choose 7 := by
  classical
  obtain ⟨C, h, -, y, -, ⟨n, -, hn⟩, k, -⟩ := keccak_front L rc 7
  obtain ⟨p⟩ : Nonempty (Cube 7 × Option (Fin 3 × Fin 320 × Fin 5) ↪ Fin 184 × Fin (2 ^ 4) × Fin (27 + 1) × Fin 32) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  let cell : Cube 7 → Gk → Option _ := fun c => Sum.elim (fun g => if h : g.2.2.1 < 5 then
    some (p (c, some (![0, 1, 2, 1, 2] g.1, g.2.1, ⟨_, h⟩))) else none) fun _ => some (p (c, none))
  let rd := fun (B : Fin 184 → Fin (2 ^ 4) → Fin (27 + 1) → Fin 32 → Z2) x => B (p x).1 (p x).2.1 (p x).2.2.1 (p x).2.2.2
  have row : ∀ B, rowb (fun _ : Unit => C) cell () B = fun c => tied rc (fun s q => rd B (c, some (s, q))) (rd B (c, none)) :=
    fun B => funext₂ fun c g => by
      rcases g with ⟨s, r, n⟩ | _
      · by_cases z : n.1 < 5
        · fin_cases s <;> simp [rowb, h.2.2.1, cell, rd, tied, store, pad5, z, add_comm]
        · simp [rowb, h.2.2.1, cell, tied, store, pad5, z]
      · simp [rowb, h.2.2.1, cell, rd, tied, store]
  have on : ∀ σ : Cube 7 → Fin 3 → Sta (Fin 320), ∃ B, rowb (fun _ : Unit => C) cell () B = fun c => tied rc (σ c) 0 :=
    fun σ => ⟨fun i a j u => Function.extend p (fun x => x.2.elim 0 fun q => σ x.1 q.1 q.2) 0 (i, a, j, u), by
      simp [row, rd, p.injective.extend_apply]⟩
  have k1 : ∀ B, let b := rowb (fun _ : Unit => C) cell () B
      C.Rel b → ∀ c, st 1 (b c) = rnds L rc 0 9 (st 0 (b c)) ∧ st 2 (b c) = rnds L rc 0 18 (st 0 (b c)) ∧
        st 2 (C.bw b 6 c) = rnds L rc 0 24 (st 0 (b c)) := fun B => by
    rw [row]
    intro b R c
    have := k _ _ R c
    simp only [b, tied, st_store] at this ⊢
    exact this
  have k2 : ∀ a : Cube 7 → Sta (Fin 320), ∃ B, (∀ c, st 0 (rowb (fun _ : Unit => C) cell () B c) = a c) ∧
      C.Rel (rowb (fun _ : Unit => C) cell () B) := fun a => by
    obtain ⟨B, e⟩ := on fun c => ![a c, rnds L rc 0 9 (a c), rnds L rc 0 18 (a c)]
    exact ⟨B, fun c => by rw [e]; exact st_store _ _ 0, by rw [e]; exact y a⟩
  have k3 : ∃ B, ¬ C.Rel (rowb (fun _ : Unit => C) cell () B) := (on fun _ => n).imp fun B e => by rw [e]; exact hn
  obtain ⟨τ, hτ⟩ := (Zk_ok hF hK).2.2
  obtain ⟨u, hu⟩ := u1_ex (F := F32) (K := K128)
  have c := cardF hF
  obtain ⟨Dom, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset F32)) (n := 20971520) (by rw [card_univ, c]; norm_num)
  obtain ⟨f⟩ : Nonempty (Fin 20971520 ↪ F32) := Function.Embedding.nonempty_of_card_le (by rw [c]; simp)
  let e := finBasisOfFinrankEq Z2 F32 hF
  let A : WrapData F32 K128 Gk (Fin 3) Unit _ Unit (Fin 32) 7 5 184 8 27 20971520 _ :=
    ⟨hF, hK, e, finBasisOfFinrankEq _ _ hK, by norm_num, fun _ => C, fun _ => rfl, cell, τ, hτ,
      fun n => f (.ofNat _ n), fun a x b y z => by
        have := congrArg Fin.val (f.injective z)
        rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y] at this⟩
  exact ⟨C, h, cell, e, _, _, τ, Dom, hD, ⟨fmt .., rfl, fun B => fmt_rel .., fun B R => k1 B ((fmt_rel ..).1 R),
      fun a => (k2 a).imp fun _ z => ⟨z.1, (fmt_rel ..).2 z.2⟩, k3.imp fun _ z R => z ((fmt_rel ..).1 R)⟩, le_rfl, le_rfl,
    A.pin_cls (w := 46) le_rfl (Fintype.card_fin _) e.equivFun.toAddEquiv hu Layered448.rawCoins,
    (Zk_ok hF hK).1 τ, (Zk_ok hF hK).2.1 τ hτ, query_distinct Dom 7⟩

abbrev F23 := GaloisField 2 23
abbrev E23 (n : ℕ) [NeZero n] := FiniteField.Extension F23 2 n
/-- The fields, the domain (all of GF(2^23)) and the back-end data of oneSample_top and staggered_top. -/
theorem compress_objects : Nat.card F23 = 2 ^ 23 ∧ 2 ^ 23 = 8388608 ∧ finrank F23 (E23 603) = 603 ∧
    finrank F23 (E23 390) = 390 ∧ finrank Z2 (E23 5) = 115 ∧
    Nonempty (TS F23 (E23 5) (Fin 6) (Fin (finrank Z2 (E23 5))) 16 5) ∧
    Nonempty (TS F23 (E23 5) (Fin 7) (Fin (finrank Z2 (E23 5))) 15 5) := by
  let _ : Fintype F23 := Fintype.ofFinite _
  let _ : Fintype (E23 5) := Fintype.ofFinite _
  have n : Nat.card F23 = 2 ^ 23 := GaloisField.card 2 23 (by norm_num)
  have c : Fintype.card F23 = 2 ^ 23 := Nat.card_eq_fintype_card.symm.trans n
  have k : finrank F23 (E23 5) = 5 := FiniteField.finrank_extension ..
  have r : finrank Z2 (E23 5) = 115 :=
    (FiniteField.finrank_zmod_extension ..).trans (by rw [GaloisField.finrank 2 (by norm_num)])
  exact ⟨n, rfl, FiniteField.finrank_extension .., FiniteField.finrank_extension .., r,
    TS.ex (by norm_num) (by norm_num) k (by rw [r]; norm_num) (by rw [c]; decide +kernel),
    TS.ex (by norm_num) (by norm_num) k (by rw [r]; norm_num) (by rw [c]; decide +kernel)⟩
/-- The layers' chi is the step of FIPS 202. -/
theorem chi_standard (A : Standards.Fips202.StateArray 1600) (y z) :
    chi (Words.row A y z) = Words.row (Standards.Fips202.χ A) y z := funext fun x => (Words.row_chi A y z x).symm
end SampledLists.LayeredInstances
#print axioms SampledLists.LayeredInstances.keccak_front
#print axioms SampledLists.LayeredInstances.keccak_format
#print axioms SampledLists.LayeredInstances.compress_objects
