import ThreeXors.Compression.NoiseSystem.ConstantsOfNoiseSystem
import ThreeXors.Compression.NoiseSystem.SettingFromCodes
import ThreeXors.Compression.NoiseSystem.SpacesOfNoiseSystem
import ThreeXors.Compression.NoiseSystem.WeakerSecurityBounds
import ThreeXors.IndependentFactors.Shifts.Reduction.InvarianceFromHintProblem
import ThreeXors.PublicKeys.PathHiding.MonotonicityOfEncodings
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses

/-! # A noise system and a generator from hard data

A form of Theorem 28.1, with circuits but no running times (`noise_system_of_hard_data`). The data are a set system with
pads, secure row schemes and quadratic generators, and a hard circuit pair. The noise is then invariant under shifts,
which gives a noise system. One of the quadratic generators also gives a generator that stretches by one bit and has
small branching programs, as in Lemma 13.15(b). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.WeakPrfs.Lin

section
open Filter Pke.Keys Pke.BiasedNoise Pke.IndependentFactors

/-- A secure quadratic generator is a pseudorandom generator on strings. Its seed has one bit for each component and
each assignment to the coordinates outside the window of that component. -/
theorem pseudorandom_of_quadratic_generator {X Pr Co : Type} [Fintype X] [DecidableEq X] [Fintype Pr] [Fintype Co]
    {q : Quadratic X Pr Co} {s N : ℕ} {ε : ℝ} (h : q.HoldsOn ∅ s ε) (φ : (Σ γ, {c // c ∉ q.win γ} → F2) ≃ Fin N) :
    Pseudorandom s ε fun (b : V N) (x : X → F2) => Quadratic.value q.word fun γ => b (φ ⟨γ, fun c => x c⟩) := by
  -- The map from seeds to components is linear and onto, so a uniform seed gives uniform components.
  let f : V N →+ ∀ γ, Bl (∅ ∪ q.win γ) := .mk' (fun b γ => ⟨fun x => b (φ ⟨γ, fun c => x c⟩), fun x x' same =>
    congrArg (fun y => b (φ ⟨γ, y⟩)) (funext fun c => same c (by simpa using c.2))⟩) fun _ _ => rfl
  have onto : Function.Surjective f := fun t =>
    let g (k : Σ γ, {c // c ∉ q.win γ} → F2) : F2 := (t k.1).1 fun c => if h : c ∉ q.win k.1 then k.2 ⟨c, h⟩ else 0
    ⟨fun k => g (φ.symm k), funext fun γ => Subtype.ext <| funext fun x => (congrArg g (φ.symm_apply_apply _)).trans
      ((t γ).2 _ _ fun c hc => dite_eq_left (by simpa using hc))⟩
  rw [Quadratic.HoldsOn, ← law_comp (law_of_surjective f onto), ← law_comp_zeroOn] at h
  rw [Pseudorandom]
  convert h using 1
  · exact law_congr fun b => funext fun x => (Quadratic.value_apply q.word (fun γ => (f b γ : Table X)) x).symm
  · exact law_id.symm.trans (law_congr fun T => funext fun x => congrArg T (funext fun c => by simp [zeroOn]))

/-- A generator with a long output and small branching programs gives one that stretches by one bit: keep the first
`l + 1` bits. -/
theorem exists_shallowStep_of_long_output {l m x s : ℕ} {ε : ℝ} {G : V l → V m → F2} (hl : l ≤ 2 ^ x) (hm : x < m)
    (prf : Pseudorandom s ε G) (prog : ∀ y, HasProg (G · y) (2 ^ x)) :
    ∃ (c : ℕ) (G' : V l → V l × F2), l + c ≤ 2 ^ (5 * (x + 2)) ∧ Obf.ShallowStep l c s ε G' := by
  -- The first `l + 1` output bits are pseudorandom and have small branching programs.
  have lt : l < 2 ^ m := hl.trans_lt (Nat.pow_lt_pow_right one_lt_two hm)
  have progs : HasProgs (fun k => ((fun i : Fin l => G k (bin m i)), G k (bin m l)) : V l → V l × F2) (2 ^ x) :=
    .prodMk (.pi fun _ => hasProgs_F2.2 (prog _)) (hasProgs_F2.2 (prog _))
  have secure : Pseudorandom s ε (fun k => ((fun i : Fin l => G k (bin m i)), G k (bin m l)) : V l → V l × F2) :=
    (prf.restrict (e := fun i : Fin (l + 1) => bin m i) fun i j e =>
      Fin.ext (bin_injOn (i.2.trans_le lt) (j.2.trans_le lt) e)).map_proj
      (f := fun y => (fun i : Fin l => y i.castSucc, y (Fin.last l))) (by fun_prop)
      (law_bijective ((Fin.snocEquiv fun _ => F2).symm.trans (Equiv.prodComm ..)).bijective)
  -- So they have a circuit of size M^4, where M = 2^(x+2).
  have one := Nat.two_pow_pos x
  have hM : 2 ≤ 2 ^ (x + 2) := by rw [pow_add]; omega
  have h1 : l + 3 ≤ 2 ^ (x + 2) := by rw [pow_add]; omega
  have h2 : 2 ^ x + 1 ≤ 2 ^ (x + 2) := by rw [pow_add]; omega
  have circ := progs.hasCirc
  simp only [len_prod, len_fun, Fintype.card_fin, len_F2, mul_one] at circ
  rw [mul_comm 5, pow_mul]
  generalize 2 ^ (x + 2) = M at *
  refine ⟨M ^ 4, _, ?_, ⟨circ.mono ?_, secure⟩, progs.mono ?_⟩
  · have : M ≤ M ^ 4 := Nat.le_self_pow (by omega) M
    have := Nat.mul_le_mul_left (M ^ 4) hM
    rw [pow_succ M 4]; omega
  · calc _ ≤ M * (M ^ 2 * M) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) h1)
      _ = _ := by ring
  · exact le_trans (by omega) (Nat.le_self_pow (by omega) M)

/-- A form of Lemma 13.15(b). A secure quadratic generator with at most 2^i components, whose windows have more than `i`
coordinates, has a seed of at most 2^(n-1) bits and 2^n outputs. So it gives a generator that stretches by one bit. -/
theorem exists_shallowStep_of_generator_family {n : ℕ} {Nd Src Ty Cmp : Type} {C : Codes} [Finite Nd] [Fintype Ty]
    [Fintype Cmp] {σ : System Nd C (Fin n)} (L : CutLaw σ Src Ty Cmp) (so : Src) (name : C.Area → C.Chunk)
    {ka i d s : ℕ} {ε : ℝ} (few : (Fintype.card Ty * 2 + 1) * Fintype.card Cmp ≤ 2 ^ i)
    (types : Fintype.card Ty * 2 + 3 ≤ 2 ^ (n - 1)) (pos : 0 < n) (lt : i < d) (short : L.size ≤ ka)
    (meets : σ.Meets ka d) (holds : L.Holds s ε) :
    ∃ (N c : ℕ) (G : V N → V N × F2), N + c ≤ 2 ^ (5 * (n + 2)) ∧ Obf.ShallowStep N c s ε G := by
  classical
  let q := L.law so name ∅
  obtain ⟨N, ⟨φ⟩⟩ : ∃ N, Nonempty ((Σ γ, {c // c ∉ q.win γ} → F2) ≃ Fin N) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  -- Each window contains the set of a short term, so it is large, and the seed is short.
  have large (γ) : d ≤ (q.win γ).card := by
    obtain ⟨t, ht, sub⟩ := L.short so name ∅ γ
    exact (meets .all t (ht.card_le.trans short) ht.noClash).trans (Finset.card_le_card sub)
  have room := places_mul_le φ (c := i) (by simpa using few) large
  have prf := pseudorandom_of_quadratic_generator (holds so name ∅) φ
  have hN : N ≤ 2 ^ (n - 1) := by
    rw [Fintype.card_fin] at room
    refine Nat.le_of_mul_le_mul_right (room.trans ?_) (Nat.two_pow_pos d)
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  -- An output is a linear form plus a few products of two linear forms, so it has a small branching program.
  obtain ⟨c, G, size, step⟩ := exists_shallowStep_of_long_output hN (by omega) prf fun y => by
    have tot (o) : HasProg (fun b : V N => Quadratic.total q.word (fun γ => b (φ ⟨γ, fun c => y c⟩)) o) 1 :=
      IsAffine.hasProg (IsAffine.sum _ fun γ => (IsProj.apply _).isAffine)
    have := (tot none).add (HasProg.sum_const Finset.univ fun π _ => (tot (some (π, 0))).mul (tot (some (π, 1))))
    refine HasProg.mono this ?_
    simp only [Finset.card_univ]
    omega
  exact ⟨N, c, G, size.trans (Nat.pow_le_pow_right two_pos (by omega)), step⟩

end

section
open Finset Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Noise Pke.IndependentFactors.Shift Pke.BiasedNoise

/-- A form of Theorem 27.20(b): the noise is invariant under shifts on a family of few spaces. The proof chooses the
names and the numbering of edges that the reduction needs. -/
theorem exists_shift_invariance {T : Setting} {Γ : T.Circ} {τ : Lane.Tools T.σ} {k u a b c e m idx s s' : ℕ} {ε : ℝ}
    (painted : T.Painted) (graded : T.Graded) (h : T.Small k u a b c) (room : T.Room τ u a b c e m)
    (named : ∃ nm, (Ledger.mk T nm).Named) (depth : Γ.e₀ + Γ.d + 1 ≤ T.E ∧ T.t + 1 ≤ T.E) (inj : T.inp.Injective)
    (lt : ∀ i, T.inp i < T.B.nH false) (mid : 0 < T.σ.mid) (good : τ.Good T.B.me)
    (edges : Fintype.card T.C.Chunk ^ (8 * e) ≤ T.B.nH true) (areas : Lane.areas e τ.b m ≤ Fintype.card T.C.Area)
    (hε : 0 ≤ ε) (laws : T.Laws τ idx s ε)
    (pads : Helped (Fin (2 ^ (2 * T.n))) (fun k r => Γ.pad.val r k Γ.d Γ.top) s ε)
    (hints : ¬Solved (fun (p : (T.Pb → F2) × T.Vec) v o => Γ.dc.val p.1 p.2 Γ.e₀ (Γ.out v o)) T.v₀ s ε)
    (size : (s' + 1) * 2 ^ (40 * T.n) ≤ s) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Keys.Sub T.X), Fintype.card ι ≤ seedBound c τ.b T.L₀ T.L.nI ∧
      BiasedNoise.Chart.Shifts V T.A.chart T.B.chart none s' (2 ^ ((T.depth + T.ht + 52) * T.n) * ε) := by
  obtain ⟨nm, named⟩ := named
  let E : Engine := ⟨⟨T, nm⟩, painted, graded, named⟩
  have inp : E.Inp := ⟨inj, lt, mid⟩
  have few (pa) : (E.laneData Γ inp pa).Few e :=
    Engine.few_laneData (S := E) h Γ inp pa room.base room.le room.depth
  obtain ⟨pa, numbered⟩ := (few 0).exists_numbered edges
  obtain ⟨ν, ν_good, short⟩ := (few pa).exists_names (Lane.Data.outputs T.B) room.words areas
  let S : Whole := ⟨E, Γ, depth, inp, pa, τ, ν, numbered, good, ν_good⟩
  exact ⟨_, _, S.seedSpace, Whole.card_seed_le (S := S) h.toBounded,
    whole_shifts (S := S) h room short hε laws pads hints size⟩

end

/-- With h types, the branching programs of the generator have size at most 2h + 3, which is at most the length of the
names of its components. -/
theorem generator_program_size_le {b H : ℕ} (big : IndependentFactors.Sig.frameLen b 24 ≤ H) :
    Fintype.card (IndependentFactors.Quad.Ty b) * 2 + 3 ≤ H := by
  have types := IndependentFactors.Quad.card_ty_le b
  have := Nat.lt_two_pow_self (n := b)
  unfold IndependentFactors.Sig.frameLen at big
  omega

open Finset Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Sig Noise Pke.IndependentFactors.Shift BiasedNoise in
/-- We choose the reference labels, check the conditions on sizes under which the noise is invariant under shifts, and
assemble the noise system. The generator comes from the same family of quadratic generators. -/
theorem noise_system_of_hard_data : NoiseSystemAndGeneratorExist := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Choose the constant `c`. The signature is then small.
  obtain ⟨nb, labelled⟩ := exists_universal_labels nR kk (1 + 4)
  obtain ⟨c, hc⟩ := exists_large nb
  refine ⟨kk, c, inferInstance, le_kk.2.2.1, fun u l D M hu circuits wide => ?_⟩
  have f := hc.fit hu circuits wide
  have le_c := f.le_c
  have le_u := f.le_u
  have le_l := f.le_l
  have le_M := f.size
  have few : kk ≤ 2 ^ u := f.areas.trans (pow (by omega))
  have hC : (codes ht kk (u / 2)).Small kk 1 u := small_codes le_rfl le_kk.2.2.2.1 (by omega)
    ((Nat.mul_le_mul_right _ (le_kk.2.2.2.1.le.trans f.areas)).trans ((pow_add ..).ge.trans (pow (by omega))))
  refine ⟨hC, fun {Nd J _ _ _ N lam} σ Λ top nodes hJ mid meets dim
    ⟨κ, π, r, v, w₀, w₁, e₀, d, labels, out, v₀, pad, last⟩
    ⟨size, _, _, depth⟩ S level tree cut ⟨pads, hints⟩ => ?_⟩
  dsimp only at size depth pads hints
  -- There are enough names for the generator family `Φ`.
  obtain ⟨x, ex⟩ : ∃ x, x = 2 ^ u := ⟨_, rfl⟩
  have hx : x ≤ 2 ^ u := ex.le
  rw [← ex] at tree cut
  have base : 2 ^ u ≤ (2 ^ (u / 2)) ^ 3 := (pow (by omega)).trans_eq (pow_mul ..)
  have names {i : ℕ} (h : 3 * i ≤ kk) :
      (2 ^ u) ^ i ≤ Nat.card ((codes ht kk (u / 2)).Area → (codes ht kk (u / 2)).Chunk) := by
    rw [card_names, pow_mul]
    exact (pow_le_pow_mul base i).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) h)
  have chunk {i j : ℕ} (h : i ≤ j) : (2 ^ (u / 2)) ^ i ≤ (2 ^ u) ^ j :=
    pow_le_pow (pow (by omega)) (Nat.two_pow_pos u) h
  obtain ⟨Φ, -, hm, -, len⟩ :=
    exists_generator_namings (b := ht) (V := Fin x) (Jx := Fin (2 ^ (8 * u))) (m := 24) (by omega)
      (nodes.trans (pow (by omega))) (hJ.trans (pow (by omega)))
      ((Fintype.card_fin _).trans_le (hx.trans (pow (by omega)))) ((Fintype.card_fin _).trans_le (pow (by omega)))
      le_kk.2.1 f.areas
  -- Choose the reference labels.
  obtain ⟨ids, rich⟩ := labelled Nd _ u (by omega) hC.area hC.cell (card_lit_lt hC nodes few (by omega))
  have coords : 10 * l ≤ N := by simpa using (meets .all ∅ (by simp) (by simp)).trans (card_le_univ _)
  have small (i) : (world nK i ids σ).Small (levelAt D) 1 u :=
    ⟨⟨hC.area.trans few, hC.cell.trans_le few, hC.region, hC.chunk, hC.part, hC.plain⟩,
      Nat.card_eq_fintype_card.trans_le nodes, f.slots,
      (Nat.le_add_left ..).trans ((hc.seeds u D (by omega)).trans f.tables)⟩
  have above {i : ℕ} (h : i ≤ c) : 2 ^ (i * N) ≤ S := (pow (Nat.mul_le_mul_right N h)).trans level
  have hN := Fintype.card_fin N
  -- The main step: every pair of noise designs is invariant under shifts.
  have shifts (i) : (world nK i ids σ).Shifts (levelAt D) ((2 ^ u) ^ aa) ((2 ^ u) ^ bb)
      (seedBound cc ht (levelAt D) (nb * u)) (S + 2 ^ N * (8 * (c * u * (D + 1)) + 3))
      (2 ^ ((2 * R + 1 + ht + 52) * N) * (1 / S ^ 3)) := fun A hA b => by
    obtain ⟨me, levels, legs, cells⟩ := hA b
    obtain ⟨me', levels', legs', cells'⟩ := hA !b
    -- The setting of the reduction for this pair meets the bounds on sizes.
    obtain ⟨T⟩ : Nonempty ((sources i (A !b).me).cutLaw Φ lam Λ top).Terms := inferInstance
    have graded := graded Φ lam Λ top (A !b) (A b) T (Fin v) (Fin r) (Fin w₀) (Fin w₁) κ π (depthAt D) v₀
      (fun n => expDebt cc aa bb (min n R) * u) Fin.val (me.trans ((Bool.not_not b).symm.trans (congrArg _ me'.symm)))
      levels' (Nat.add_pos_left (Nat.succ_pos _) D) rich
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := le_cc
    have hs : (setting Φ lam Λ top (A !b) (A b) T (Fin v) (Fin r) (Fin w₀) (Fin w₁) κ π (depthAt D) v₀
        (fun n => expDebt cc aa bb (min n R) * u) Fin.val).Small 1 u aa bb cc :=
      { toBounded := .of_graded graded c₁ c₂ c₃ c₄ c₅ c₆ fun _ _ =>
          (congrArg (fun m => (ht + 1) * (14 * m + 7)) hm).trans_le c₇
        A := levels'.symm ▸ small i
        B := levels.symm ▸ small i
        level := f.level
        ids := f.ids
        consts := f.consts
        kind := f.kind
        V := (Fintype.card_fin _).trans_le (by omega)
        W₀ := (Fintype.card_fin _).trans_le (by omega)
        W₁ := (Fintype.card_fin _).trans_le (by omega)
        J := hJ
        Pb := (Fintype.card_fin _).trans_le (by omega)
        π := show π ≤ _ by omega
        cmp := by simpa only [Fintype.card_fun, Fintype.card_fin] using chunk (len.trans_le c₈)
        nLegA := legs'.le
        nLegB := legs.le
        nHA e := (congrFun cells' e).le
        nHB e := (congrFun cells e).le
        word n hn := (congrArg (expDebt cc aa bb · * u) (min_eq_left hn)).le }
    clear c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
    -- The row schemes are secure at every depth.
    have rows (e) (he : e ≤ σ.last) : RowsHold (σ.padTree J e lam) (Fin x) (Fin (2 ^ (8 * u))) (4 * (kk * u))
        (S ^ 3) (1 / S ^ 3) := by
      refine ⟨le_trans ?_ ((chunk (i := 7 * Φ.m + 3) le_rfl).trans ((pow_mul ..).ge.trans (pow ?_))), tree.rows e he⟩
      · simpa only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] using
          (((fallAt Φ lam Λ (.free false)).treeCommon e).option Φ.tag).card_le
      · rw [hm, mul_comm]
        exact (Nat.mul_le_mul_right u le_kk.2.2.2.2.2).trans (Nat.le_mul_of_pos_left _ (by decide))
    -- Apply Theorem 27.20(b), with the pads, the generator family and the circuit pair.
    have main := exists_shift_invariance (Γ := ⟨labels, e₀, out, pad, d, last, v₀⟩) (τ := tools Φ lam Λ (A b).me)
      (e := ee) (m := 24) (idx := 4 * (kk * u)) (s := S ^ 3) (s' := S + 2 ^ N * (8 * (c * u * (D + 1)) + 3))
      (painted ..) graded hs
      { base := base.trans_eq (by rw [card_chunk])
        le := le_rfl
        depth := by
          rw [card_chunk]
          refine ((stacks_le (SlotW.card_le.trans ?_) hc.gates).trans (circuits.trans base)).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos _) three_le_ee)
          simp only [Fintype.card_fin]
          gcongr
          omega
        words _ := hm.le
        coords := by convert f.coords.trans (coords.trans_eq hN.symm) using 4 }
      (hs.exists_named (.inl none) (tyNum ht) (cell_eq Φ lam Λ top _ _ T _ _ _ _ κ π _ v₀ _ _) le_rfl legs'.ge
        (fun n hn => (congrArg (expDebt cc aa bb · * u) (min_eq_left hn)).ge)
        (names ((Nat.le_add_right ..).trans le_kk.1)))
      ⟨(add_comm ..).trans_le (Nat.add_le_add (Nat.le_add_left ..) depth), Nat.le_add_right ..⟩
      Fin.val_injective (fun j =>
        (j.2.trans_le (show v ≤ 2 ^ u by omega)).trans_le
          ((Nat.le_self_pow (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) three_le_ee)).ne' _).trans
            (congrFun cells _).ge))
      mid (good_tools Φ lam Λ top _)
      (((congrArg (· ^ _) card_chunk).trans_le (chunk le_rfl)).trans (congrFun cells _).ge)
      (((Nat.le_add_left ..).trans le_kk.1).trans card_area.ge)
      (by positivity)
      ⟨(cut Φ _ (len.trans_le le_kk.2.1)).withTerms T, fun _ _ => ⟨_, tree.pad _ le_rfl⟩, fun _ _ => rows _ le_rfl,
        fun _ _ _ _ => rows _ (Λ.dep_le _), ⟨_, tree.pad _ le_rfl⟩, ⟨_, tree.pad _ σ.mid_le_last⟩,
        fun _ => ⟨_, tree.pad _ le_rfl⟩, fun _ _ _ => rows _ (Λ.dep_le _)⟩
      (by rw [Setting.n, hN, pow_mul 2 2]; exact pads) hints (by
        rw [Setting.n, hN]
        exact reduction_size_le_cube (pow (by omega)) (f.tables.trans (pow (by omega)))
          ((pow_mul' ..).ge.trans (above (by omega))) (above (by omega)))
    rw [Setting.n, hN] at main
    obtain ⟨ι, _, V, card, main⟩ := main
    exact ⟨ι, _, V, by convert card using 2 <;> rfl, by convert main using 6⟩
  refine ⟨?_, ?_⟩
  swap
  -- The generator with one bit of stretch comes from one member of the generator family.
  · have S1 : 1 ≤ S := Nat.one_le_two_pow.trans level
    have cube : S ≤ S ^ 3 := Nat.le_self_pow (by omega) S
    have less : (1 : ℝ) / S ^ 3 ≤ 1 / S := one_div_le_one_div_of_le (by exact_mod_cast S1) (by exact_mod_cast cube)
    have big := generator_program_size_le (le_kk.2.1.trans f.areas)
    have kpos := le_kk.2.2.2.2.2
    have pos : u ≤ kk * u := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨n, c', G, a, b⟩ :=
      exists_shallowStep_of_generator_family ((sources false false).cutLaw Φ lam Λ top) none (fun _ => Φ.tag true)
      (ka := ka) (i := u + kk * u) (d := 10 * l) (by
        rw [Fintype.card_fun, Fintype.card_fin Φ.len, pow_add]
        exact Nat.mul_le_mul (((Nat.add_le_add_left (by decide) _).trans big).trans (pow (Nat.div_le_self _ 2)))
          ((pow_le_pow_mul hC.chunk _).trans
            (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (len.trans_le le_kk.2.1))))))
      (big.trans (pow (show u / 2 ≤ N - 1 by omega))) (by omega) (by omega)
      (by have := le_nB; show 42 ≤ ka; unfold ka; omega) meets (cut Φ _ (len.trans_le le_kk.2.1))
    exact ⟨n, c', G, a, b.mono cube less⟩
  -- Invariance under shifts gives the noise system. Hardness S³ pays for the loss of the reduction.
  refine (((extras nK ids σ).hasBlockSystem (extras_co nK ids σ ids) (extras_row nK ids σ ids) rfl (shifts false)
    (shifts true) (small false) (e := u) (s' := S) ?_ (names le_kk.2.2.2.2.1) meets
    (dim.trans_eq (congrArg _ hN.symm)) (hc.seeds u D (by omega)) f.tables (by omega) (by rw [hN])).weaken le_rfl
    (by omega) le_rfl).mono le_rfl (reduction_loss_le_inv
      (by exact_mod_cast (pow (i := 1) (by omega)).trans (above (i := 1) (by omega)))
      (by exact_mod_cast above hc.loss))
  exact (pow_mul' ..).ge.trans (pow ((Nat.mul_le_mul_right u
    ((Nat.le_mul_of_pos_left _ (by decide)).trans le_kk.2.2.2.2.1)).trans wide))

end Pke.WeakPrfs.Lin
