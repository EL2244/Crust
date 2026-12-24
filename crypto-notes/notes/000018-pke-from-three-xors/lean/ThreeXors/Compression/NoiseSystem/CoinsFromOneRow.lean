import Mathlib
import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.Compression.Noise.ThinnessOfNoise
import ThreeXors.Compression.NoiseSystem.CommonZerosOfSeed
import ThreeXors.Compression.NoiseSystem.SystemWithCoins
import ThreeXors.ThinTables.Tables.SamplingThinSpaces

/-! # Coins from invariance under shifts

The paper takes the coin maps from a quadratic generator (Lemma 13.15(a)). The formal proof takes them from a further
pair of noise specifications that is invariant under shifts.

Give its noise the argument 1, and select the points at which the aggregates, the masks t_l and the tables m_g of all
other frames vanish. There the first component of the noise vector is f_* plus a sum of products of two main cofactors.
It hides a uniform shift from P, and P contains all functions of the column. So on row 0 this quadratic expression looks
uniform at the selected points (`coins_look_uniform`), and it serves as the coins (`rowCoins`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Block

variable {X : Type}

theorem Bl_mul_le_of_subset_inter [DecidableEq X] {S T W : Finset X} (h : W ⊆ S ∩ T) : Bl S * Bl T ≤ Bl W :=
  Bl_mul_le.trans (Bl_antitone h)

end Pke.Keys.Block

/-! ## Reading a space on one row -/

namespace Pke.Keys

set_option synthInstance.maxSize 1024

open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {H : Finset X} {S word : Sub X} {c d : ℕ}

/-- Reads a table on one row: the coordinates in `H` are set to those of `z`. -/
def overwrite (H : Finset X) (z : X → F2) : Table X →ₗ[F2] Table X := LinearMap.funLeft F2 F2 fun x => H.piecewise z x

omit [Fintype X] in
/-- The tables blind to `W`, read on one row, are the tables blind to both `H` and `W`. -/
theorem map_overwrite_Bl (H W : Finset X) (z : X → F2) : (Bl W).map (overwrite H z) = Bl (H ∪ W) :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ h => Bl.comp_piecewise h H z) fun t h =>
    ⟨t, Bl.mono h subset_union_right, funext (Bl.apply_piecewise (Bl.mono h subset_union_left) z)⟩

/-- Let the windows of a space have at least `d` coordinates outside `H`, and let the tables blind to these coordinates
be inputs. Read on one row, the space has windows of at least `#H + d` coordinates, and its products with functions of
the row are inputs. -/
theorem Spanned.map_overwrite (h : Spanned S c fun W => Bl (W ∩ Hᶜ) ≤ word ∧ d ≤ #(W ∩ Hᶜ)) (z : X → F2) :
    Spanned (S.map (overwrite H z)) c (#H + d ≤ ·.card) ∧ Bl Hᶜ * S.map (overwrite H z) ≤ word := by
  obtain ⟨ι, _, W, hι, hW, rfl⟩ := h
  simp only [Submodule.map_iSup, map_overwrite_Bl, Submodule.mul_iSup]
  refine ⟨⟨ι, _, _, hι, fun i => ?_, rfl⟩, iSup_le fun i => (Block.Bl_mul_le_of_subset_inter ?_).trans (hW i).1⟩
  · have := (hW i).2
    rw [← sdiff_eq_inter_compl] at this
    have := card_sdiff_add_card (W i) H
    rw [union_comm]
    omega
  · exact subset_inter inter_subset_right (inter_subset_left.trans subset_union_right)

end Pke.Keys

/-! ## The coins -/

namespace Pke.BiasedNoise

open Pke.Keys Chart

open Finset in
/-- The bound on 2^|H| (|ω| + 1) in (Sizes): the strings of `r` bits for all rows together are much shorter than a
table. -/
theorem rows_short {X : Type} [Fintype X] [DecidableEq X] {H : Finset X} {r k l : ℕ}
    (short : r * 2 ^ (#H + 10 * l) ≤ k * 2 ^ (l + Fintype.card X)) (col : 10 * l ≤ #Hᶜ) (hk : k + 1 ≤ 2 ^ l) :
    2 ^ #H * (r + 1) * 2 ^ (10 * l) ≤ 2 ^ (Fintype.card X + 2 * l) := by
  have cols : 2 ^ (#H + 10 * l) ≤ 1 * 2 ^ (l + Fintype.card X) := by
    have := H.card_add_card_compl
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans (one_mul _).ge
  calc _ = r * 2 ^ (#H + 10 * l) + 2 ^ (#H + 10 * l) := by ring
    _ ≤ 2 ^ l * 2 ^ (l + Fintype.card X) :=
        (add_le_add short cols).trans ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ hk))
    _ = _ := by ring

variable {X G ι : Type} (V : ι → Keys.Sub X) (A B : Chart X G) (g₀ : G)

open Classical in
/-- The spaces of the second seed. It consists of the aggregates, the tables of the frames other than `g₀`, and the
masks. -/
noncomputable def rowSeeds : ι ⊕ G ⊕ A.Lane → Keys.Sub X
  | .inl i => V i
  | .inr (.inl g) => if g = g₀ then ⊥ else A.M B g
  | .inr (.inr l) => A.B l

open Classical in
/-- The spaces of the summand f_* (`none`) and of the factors of the coins. The factors are the main cofactors of the
noise factors with the frame `g₀`. -/
noncomputable def rowParts : Option A.Lane → Keys.Sub X
  | none => A.S
  | some l => if A.frame l = g₀ then A.L l else ⊥

variable {V A B}

open Classical in
/-- The second seed, taken from the aggregates `κ` and the given tables `T`. -/
private noncomputable def seedsOf (κ : ι → Table X) (T : Tables A B) : ι ⊕ G ⊕ A.Lane → Table X
  | .inl i => κ i
  | .inr (.inl g) => if g = g₀ then 0 else T.m g
  | .inr (.inr l) => T.t l

open Classical in
/-- The first summand and the factors of the coins, taken from the hidden tables `T'`. -/
private noncomputable def partsOf (T' : Tables B A) : Option A.Lane → Table X
  | none => T'.m g₀
  | some l => if A.frame l = g₀ then T'.w l else 0

variable {g₀}

/-- The second seed does not depend on the argument of the noise. -/
private theorem seedsOf_withFrame (κ : ι → Table X) (T : Tables A B) (m : Table X) :
    seedsOf g₀ κ (T.withFrame g₀ m) = seedsOf g₀ κ T := funext fun j => by
  rcases j with _ | g | _
  · rfl
  · by_cases e : g = g₀ <;> simp [seedsOf, Tables.withFrame_m, e]
  · simp [seedsOf]

variable [Fintype G] [Fintype ι]

/-- At the selected points and for the argument 1, the first component of the noise vector is the expression for the
coins. All that is left of a noise factor is its main cofactor, and that only if its frame is `g₀`. -/
private theorem zeros_mul_N (hA : A.Pointed g₀) (κ : ι → Table X) (T : Tables A B) (T' : Tables B A) (z : Table X) :
    zeros (seedsOf g₀ κ T) * (zeros κ * (N (T.withFrame g₀ 1) T' none + z)) =
      zeros (seedsOf g₀ κ T) * (fold (partsOf g₀ T') + z) := by
  classical
  funext x
  simp only [Pi.mul_apply]
  rcases F2.eq_zero_or_one (zeros (seedsOf g₀ κ T) x) with h | h
  · simp [h]
  have zero (j) : seedsOf g₀ κ T j x = 0 := (F2.eq_zero_or_one _).resolve_right fun e => by
    rw [zeros_apply, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [e, CharTwo.add_self_eq_zero])] at h
    exact zero_ne_one h
  have seed (i) : κ i x = 0 := zero (.inl i)
  have base (l) : T.t l x = 0 := zero (.inr (.inr l))
  have frame (g) : (T.withFrame g₀ 1).m g x = if g = g₀ then 1 else 0 := by
    have := zero (.inr (.inl g))
    by_cases e : g = g₀ <;> simp_all [seedsOf, Tables.withFrame_m]
  simp [zeros_apply, seed, N, fold, pairs, partsOf, Tables.lane, Tables.offset, frame, base, hA.helper_ne, ite_apply]

variable [Fintype X]

omit [Fintype G] [Fintype ι] in
/-- The second seed and the tables of the coins are independent, and each is uniform in its space. -/
private theorem law_seedsOf_partsOf [Finite G] [Finite ι] (hB : B.H g₀ = ⊥) {α : Type}
    (F : (ι ⊕ G ⊕ A.Lane → Table X) → (Option A.Lane → Table X) → α) :
    (law fun p : (∀ i, V i) × Coins A B × Coins B A =>
      F (seedsOf g₀ (fun i => p.1 i) p.2.1.val) (partsOf g₀ p.2.2.val)) =
      law fun p : (∀ j, rowSeeds V A B g₀ j) × ∀ a, rowParts A g₀ a => F (fun j => p.1 j) fun a => p.2 a := by
  classical
  -- Selecting these tables is an additive map `φ` into the product of their spaces.
  have seeds (p : (∀ i, V i) × Coins A B × Coins B A) (j) :
      seedsOf g₀ (fun i => p.1 i) p.2.1.val j ∈ rowSeeds V A B g₀ j := by
    rcases j with i | g | l
    · exact (p.1 i).2
    · simp only [seedsOf, rowSeeds]
      split_ifs
      exacts [rfl, (p.2.1 (.inl g)).2]
    · exact (p.2.1 (.inr (.inl l))).2
  have parts (p : (∀ i, V i) × Coins A B × Coins B A) (a) : partsOf g₀ p.2.2.val a ∈ rowParts A g₀ a := by
    rcases a with _ | l
    · exact (M_eq hB).le (p.2.2 (.inl g₀)).2
    · simp only [partsOf, rowParts]
      split_ifs
      exacts [(p.2.2 (.inr (.inr (.inr l)))).2, rfl]
  let φ : (∀ i, V i) × Coins A B × Coins B A →+ (∀ j, rowSeeds V A B g₀ j) × ∀ a, rowParts A g₀ a :=
    .mk' (fun p => (fun j => ⟨_, seeds p j⟩, fun a => ⟨_, parts p a⟩)) fun p q => by
      refine Prod.ext (funext fun j => Subtype.ext ?_) (funext fun a => Subtype.ext ?_)
      · rcases j with _ | g | _
        · rfl
        · by_cases e : g = g₀ <;> simp [seedsOf, e, Coins.val]
        · rfl
      · rcases a with _ | l
        · rfl
        · by_cases e : A.frame l = g₀ <;> simp [partsOf, e, Coins.val]
  -- It is onto: put each table back in its place, and let the remaining ones be 0.
  have onto : Function.Surjective φ := fun ⟨k, w⟩ => by
    have frame (g) : (k (.inr (.inl g)) : Table X) ∈ A.M B g := by
      have := (k (.inr (.inl g))).2
      simp only [rowSeeds] at this
      split_ifs at this
      exacts [bot_le (a := A.M B g) this, this]
    have leg (l) : (w (some l) : Table X) ∈ A.L l := by
      have := (w (some l)).2
      simp only [rowParts] at this
      split_ifs at this
      exacts [this, bot_le (a := A.L l) this]
    refine ⟨(fun i => k (.inl i), fun
      | .inl g => ⟨_, frame g⟩
      | .inr (.inl l) => k (.inr (.inr l))
      | _ => 0, fun
      | .inl _ => ⟨w none, Submodule.mem_sup_left (w none).2⟩
      | .inr (.inr (.inr l)) => ⟨_, leg l⟩
      | _ => 0), Prod.ext (funext fun j => Subtype.ext ?_) (funext fun a => Subtype.ext ?_)⟩
    · rcases j with _ | g | _
      · rfl
      · change (if g = g₀ then 0 else _) = _
        split_ifs with e
        exacts [Eq.symm (by simpa only [rowSeeds, e, ite_true, Submodule.mem_bot] using (k (.inr (.inl g))).2), rfl]
      · rfl
    · rcases a with _ | l
      · rfl
      · change (if A.frame l = g₀ then _ else 0) = _
        split_ifs with e
        exacts [rfl, Eq.symm (by simpa only [rowParts, e, ite_false, Submodule.mem_bot] using (w (some l)).2)]
  -- An additive map that is onto preserves the uniform distribution.
  exact law_comp (law_of_surjective φ onto) fun p => F (fun j => p.1 j) fun a => p.2 a

variable [DecidableEq X] {H : Finset X} {s s' c d : ℕ} {ε : ℝ}

omit [Fintype X] in
/-- A table read on row 0 depends only on the column. -/
private theorem row_mem (t : Table X) : Keys.overwrite H 0 t ∈ Bl H :=
  Bl.mono (Bl.comp_piecewise (W := ∅) (by simp) H 0) Finset.subset_union_left

omit [Fintype X] in
/-- A function of the column is the same on every row. -/
private theorem row_eq {t : Table X} (h : t ∈ Bl H) : Keys.overwrite H 0 t = t := funext (Bl.apply_piecewise h 0)

omit [Fintype X] in
/-- Reading on row 0 preserves products. -/
private theorem row_mul (t t' : Table X) :
    Keys.overwrite H 0 (t * t') = Keys.overwrite H 0 t * Keys.overwrite H 0 t' := rfl

/-- Reading on row 0 costs no gates. -/
private theorem isProj_row : IsProj (Keys.overwrite H 0 : Table X → Table X) := .pi fun _ => .apply _

/-- Given the second seed, the coins look uniform at the selected points of row 0. The reduction forms the seed and the
coins from what it sees in Definition 13.12, and a uniform shift makes the coins uniform. -/
private theorem coins_look_uniform (h : Shifts V A B g₀ s ε) (hA : A.Pointed g₀) (hB : B.H g₀ = ⊥) (hP : Bl H ≤ A.P)
    (hs : s' + 2 ^ Fintype.card X * (Fintype.card (ι ⊕ G ⊕ A.Lane) + 1) ≤ s) :
    (law fun p : (∀ j, rowSeeds V A B g₀ j) × ∀ a, rowParts A g₀ a => (fun j => (p.1 j : Table X),
      Keys.overwrite H 0 (zeros fun j => (p.1 j : Table X)) *
        Keys.overwrite H 0 (fold fun a => (p.2 a : Table X)))) ≈[s', ε]
      law fun p : (∀ j, rowSeeds V A B g₀ j) × Bl H => (fun j => (p.1 j : Table X),
        Keys.overwrite H 0 (zeros fun j => (p.1 j : Table X)) * (p.2 : Table X)) := by
  classical
  -- The reduction `f` picks out the second seed, and keeps the first component of the noise vector at the selected
  -- points of row 0.
  let W : Type := (ι → Table X) × Tables A B × (Option B.Lane → Table X)
  let f (p : W) : (ι ⊕ G ⊕ A.Lane → Table X) × Table X :=
    (seedsOf g₀ p.1 p.2.1, Keys.overwrite H 0 (zeros (seedsOf g₀ p.1 p.2.1) * p.2.2 none))
  -- Its cost is that of finding the selected points, and one more gate at each point.
  have given (j) : IsProj fun p : W => p.2.1 j := (IsProj.apply j).comp IsProj.id.snd.fst
  have seeds : IsProj fun p : W => seedsOf g₀ p.1 p.2.1 := .pi fun j => by
    rcases j with _ | g | _
    exacts [(IsProj.apply (δ := fun _ : ι => Table X) _).comp IsProj.id.fst, .ite _ (.const _) (given _), given _]
  have cut : HasCirc (fun q : W × Table X => q.2 * q.1.2.2 none) (Fintype.card (X → F2) * 1) :=
    HasCirc.pi_const fun x => IsProj.op (· * ·) (f := fun q : W × Table X => q.2 x) (g := fun q => q.1.2.2 none x)
      ((IsProj.apply x).comp IsProj.id.snd) ((IsProj.apply x).comp ((IsProj.apply _).comp IsProj.id.fst.snd.snd))
  have hf : HasCirc f (2 ^ Fintype.card X * (Fintype.card (ι ⊕ G ⊕ A.Lane) + 1)) :=
    ((seeds.hasCirc (s := 0)).prodMk (isProj_row.comp_circ ((hasCirc_zeros.comp_proj seeds).share cut))).mono
      (by simp [mul_add])
  -- So is its sum with the coins.
  have moved := (h 1).map hf hs
  simp only [law_map, f, view, seedsOf_withFrame, zeros_mul_N hA] at moved
  simp only [Pi.zero_apply, add_zero, row_mul, map_add] at moved
  let F (k : ι ⊕ G ⊕ A.Lane → Table X) (t : Table X) := (k, Keys.overwrite H 0 (zeros k) * t)
  rw [law_seedsOf_partsOf hB fun k w => F k (Keys.overwrite H 0 (fold w))] at moved
  refine Eq.subst (motive := (_ ≈[s', ε] ·)) ?_ moved
  -- On row 0, the first component of a uniform shift is a uniform function of the column.
  have onto : law (fun z : A.shifts B 1 => (⟨_, row_mem (H := H) (z.1 none)⟩ : Bl H)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun z : A.shifts B 1 => (⟨_, row_mem (z.1 none)⟩ : Bl H)) fun _ _ => rfl)
      fun t => ⟨⟨fun o => o.elim t 0, fun o _ => by
        cases o
        exacts [⟨t, hP t.2, one_mul _⟩, zero_mem _]⟩, Subtype.ext (row_eq t.2)⟩
  rw [law_comp_snd (fun _ => onto) fun p : ((∀ i, V i) × Coins A B × Coins B A) × Bl H =>
      F (seedsOf g₀ (fun i => p.1.1 i) p.1.2.1.val) (Keys.overwrite H 0 (fold (partsOf g₀ p.1.2.2.val)) + p.2),
    law_prod', law_prod']
  have move := law_comp_snd (fun p : (∀ j, rowSeeds V A B g₀ j) × ∀ a, rowParts A g₀ a =>
    law_add_left (⟨_, row_mem (fold fun a => (p.2 a : Table X))⟩ : Bl H)) fun p => F (fun j => p.1.1 j) p.2
  rw [law_prod', law_prod'] at move
  refine (Law.bind_congr _ fun t : Bl H => ?_).trans (move.trans (Law.bind_congr _ fun t => ?_))
  exacts [law_seedsOf_partsOf hB fun k w => F k (Keys.overwrite H 0 (fold w) + t),
    law_fst fun k : ∀ j, rowSeeds V A B g₀ j => F (fun j => k j) t]

section Samplers
variable (V B) {word : Keys.Sub X} (rows : Bl Hᶜ ≤ word) (cols : Bl H ≤ word)
  (mul : ∀ a, Bl Hᶜ * (rowParts A g₀ a).map (Keys.overwrite H 0) ≤ word) {r : Option A.Lane → ℕ}
  (g : ∀ a, Pke.V (r a) →ₗ[F2] (rowParts A g₀ a).map (Keys.overwrite H 0))
  {e : (∀ a, Pke.V (r a)) ≃ (Fin (len (∀ a, Pke.V (r a))) → F2)}

/-- The coin maps, for linear samplers `g` of the spaces `rowParts` read on row 0. The map `e` joins the inputs of the
samplers into one string. -/
noncomputable def rowCoins (he : IsRenaming e) :
    CoinMaps word (ι ⊕ G ⊕ A.Lane → Table X) (Fin (len (∀ a, Pke.V (r a))) → F2) :=
  let lane (a : Option (A.Plane × Fin 2)) : Option A.Lane := a.map fun q => (q.1, decide (q.2 = 1))
  { rows := H
    Pr := A.Plane
    seeds := .pi Set.univ (rowSeeds V A B g₀)
    sel k := Keys.overwrite H 0 (zeros k)
    sel_mem k _ := by exact row_mem _
    part a o := g (lane a) (e.symm o (lane a))
    part_mem a o := by
      obtain ⟨t, -, ht⟩ := (g (lane a) (e.symm o (lane a))).2
      exact ht ▸ row_mem t
    part_zero a := by rw [he.symm.map_zero]; simp
    mem a s := by
      have : (fun x : X → F2 => (g (lane a) (e.symm (s fun c => x c) (lane a)) : Table X) x) =
          ∑ v, (fun x : X → F2 => if (fun c : H => x c) = v then 1 else 0) *
            (g (lane a) (e.symm (s v) (lane a)) : Table X) := funext fun x => by simp
      refine this ▸ sum_mem fun v _ => mul _ (Submodule.mul_mem_mul (fun x x' h => ?_) (g _ _).2)
      rw [show (fun c : H => x c) = fun c : H => x' c from funext fun c => h c (by simp)]
    row_le := rows
    col_le := cols }

/-- These coin maps have short strings, a small circuit for selecting columns, and enough selected columns. They are
secure if the pair of specifications is invariant under shifts. -/
theorem rowCoins_spec (he : IsRenaming e) (hA : A.Pointed g₀) (hB : B.H g₀ = ⊥) (hP : Bl H ≤ A.P)
    (short : ∀ a, r a * 2 ^ (H.card + d) ≤ 2 ^ (c + Fintype.card X)) (onto : ∀ a, Function.Surjective (g a)) :
    let Γ := rowCoins V B rows cols mul g he
    len (∀ a, Pke.V (r a)) * 2 ^ (H.card + d) ≤ (2 * Fintype.card A.Plane + 1) * 2 ^ (c + Fintype.card X) ∧
      HasCirc Γ.sel (2 ^ Fintype.card X * Fintype.card (ι ⊕ G ⊕ A.Lane)) ∧
      (∀ x, 1 / 2 ^ Fintype.card (ι ⊕ G ⊕ A.Lane) ≤ (unifOn Γ.seeds).pr fun k => Γ.sel k x = 1) ∧
      ∀ s s' ε, Shifts V A B g₀ s ε → s' + 2 ^ Fintype.card X * (Fintype.card (ι ⊕ G ⊕ A.Lane) + 1) ≤ s →
        Γ.Secure s' ε := by
  classical
  refine ⟨?_, isProj_row.comp_circ hasCirc_zeros, fun x => le_pr_zeros _ _, fun s s' ε h hs => ?_⟩
  -- The length of the string is the sum of the lengths for all parts.
  · rw [len_pi, Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => by simpa using short a).trans_eq ?_
    simp [mul_comm]
  -- Security is `coins_look_uniform`, since the sampled parts and the seed have the right distributions.
  · have parts : (law fun (o : ∀ a, Pke.V (r a)) a => (g a (o a) : Table X)) =
        law fun (w : ∀ a, rowParts A g₀ a) a => Keys.overwrite H 0 (w a) := law_pi_congr fun a =>
      (law_comp (law_of_surjective (g a).toAddMonoidHom (onto a)) Subtype.val).trans
        (law_eq_unifOn ((Keys.overwrite H 0).domRestrict (rowParts A g₀ a)).toAddMonoidHom fun y => by simp).symm
    have seeds : law (fun (k : ∀ j, rowSeeds V A B g₀ j) =>
        (⟨fun j => k j, fun j _ => (k j).2⟩ : Submodule.pi Set.univ (rowSeeds V A B g₀))) = unif _ :=
      law_bijective ⟨fun _ _ e => funext fun j => Subtype.ext (congrFun (congrArg Subtype.val e) j),
        fun k => ⟨fun j => ⟨k.1 j, k.2 j trivial⟩, rfl⟩⟩
    unfold rowCoins
    rw [CoinMaps.Secure, ← law_comp_fst fun _ => seeds, ← law_comp_fst (Ξ := Bl H) fun _ => seeds]
    refine Eq.subst (motive := (· ≈[s', ε] _)) (Eq.symm ?_) (coins_look_uniform h hA hB hP hs)
    refine law_prod_congr fun k => ?_
    let F (w : Option A.Lane → Table X) :=
      (fun j => (k j : Table X), Keys.overwrite H 0 (zeros fun j => (k j : Table X)) * fold w)
    exact (law_equiv e.symm fun o => F fun a => g a (o a)).trans
      ((law_comp_congr parts F).trans (law_congr fun w => by simp [F, fold, pairs, row_mul]))

end Samplers

variable (V A B) in
/-- Coin maps with the rows `H` exist if the space S and the spaces of the main cofactors are spanned by at most 2^c
windows, whose parts outside `H` are large and give input tables. -/
theorem exists_coinMaps (hA : A.Pointed g₀) (hB : B.H g₀ = ⊥) (hP : Bl H ≤ A.P) {word : Keys.Sub X}
    (rows : Bl Hᶜ ≤ word) (cols : Bl H ≤ word)
    (sinks : Spanned A.S c fun W => Bl (W ∩ Hᶜ) ≤ word ∧ d ≤ (W ∩ Hᶜ).card)
    (legs : ∀ l, Spanned (A.L l) c fun W => Bl (W ∩ Hᶜ) ≤ word ∧ d ≤ (W ∩ Hᶜ).card) :
    ∃ (r : ℕ) (Γ : CoinMaps word (ι ⊕ G ⊕ A.Lane → Table X) (Fin r → F2)), Γ.rows = H ∧
      Fintype.card Γ.Pr = Fintype.card A.Plane ∧
      r * 2 ^ (H.card + d) ≤ (2 * Fintype.card A.Plane + 1) * 2 ^ (c + Fintype.card X) ∧
      (∀ a x, HasCirc (Γ.part a · x) (2 ^ c)) ∧
      HasCirc Γ.sel (2 ^ Fintype.card X * Fintype.card (ι ⊕ G ⊕ A.Lane)) ∧
      (∀ x, 1 / 2 ^ Fintype.card (ι ⊕ G ⊕ A.Lane) ≤ (unifOn Γ.seeds).pr fun k => Γ.sel k x = 1) ∧
      ∀ s s' ε, Shifts V A B g₀ s ε → s' + 2 ^ Fintype.card X * (Fintype.card (ι ⊕ G ⊕ A.Lane) + 1) ≤ s →
        Γ.Secure s' ε := by
  classical
  -- Read on row 0, each of the spaces has few large windows, and so has a sampler with a short input.
  have wide (a) : Spanned ((rowParts A g₀ a).map (Keys.overwrite H 0)) c (H.card + d ≤ ·.card) ∧
      Bl Hᶜ * (rowParts A g₀ a).map (Keys.overwrite H 0) ≤ word := by
    refine Spanned.map_overwrite ?_ 0
    rcases a with _ | l
    · exact sinks
    · simp only [rowParts]
      split_ifs
      exacts [legs l, ⟨Empty, inferInstance, Empty.elim, by simp, fun i => i.elim, (iSup_of_empty _).symm⟩]
  choose r g short onto circ using fun a => (wide a).1.exists_sampler
  obtain ⟨e, he⟩ := exists_isRenaming (∀ a, Pke.V (r a))
  obtain ⟨bits, rest⟩ := rowCoins_spec V B rows cols (fun a => (wide a).2) g he hA hB hP short onto
  exact ⟨_, rowCoins V B rows cols (fun a => (wide a).2) g he, rfl, rfl, bits,
    fun a x => (circ _ x).comp_proj ((IsProj.apply _).comp he.proj_symm), rest⟩

end Pke.BiasedNoise
