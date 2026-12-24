import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.Pads.Splitting.MovingWindows
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! # Reading a point as an address, blocks and a row

To lay a table in two parts over the coordinates of a pad, we read each point as an address, a block for each player and
a row (`exists_address_blocks_row`). A subcube in suitable directions G meets each row at most once. Since the rows err
independently, such a subcube is very unlikely to have many errors (`pd_over`).

This belongs to step 5 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.BiasedNoise.Node Classical

/-- Let D and Z be rules, as in Definition 18.16. A point is determined by an address, a block for each player and a
row, where the coordinates in `D l` affect only block l, those in `Z 1` only the address, and those in `Z 0` or in G
only the row. -/
theorem exists_address_blocks_row {n : ℕ} {Pl : Type} [Fintype Pl] {R P R' P' G : Finset (Fin n)}
    {D : Pl → V n → Finset (Fin n)} {Z : Fin 2 → V n → Finset (Fin n)} (hD : IsRule R P D) (hZ : IsRule R' P' Z)
    (dRP : Disjoint R P) (dRP' : Disjoint R P') (dPR' : Disjoint P R') (dPP' : Disjoint P P') (dR'P' : Disjoint R' P')
    (gR : Disjoint G R) (gP : Disjoint G P) (gR' : Disjoint G R') (gP' : Disjoint G P') :
    ∃ φ : V n → V n × (Pl → V (#P + 1)) × V n, Function.Injective φ ∧
      (∀ l x x', (∀ c ∉ D l x, x c = x' c) →
        (φ x).1 = (φ x').1 ∧ (φ x).2.2 = (φ x').2.2 ∧ ∀ l', l' ≠ l → (φ x).2.1 l' = (φ x').2.1 l') ∧
      (∀ x x', (∀ c ∉ Z 0 x, x c = x' c) → (φ x).1 = (φ x').1 ∧ (φ x).2.1 = (φ x').2.1) ∧
      (∀ x x', (∀ c ∉ Z 1 x, x c = x' c) → (φ x).2.1 = (φ x').2.1 ∧ (φ x).2.2 = (φ x').2.2) ∧
      ∀ x x', (∀ c ∉ G, x c = x' c) → (φ x).1 = (φ x').1 ∧ (φ x).2.1 = (φ x').2.1 := by
  classical
  -- Number the coordinates of P, so that all blocks have the same length.
  obtain ⟨em⟩ : Nonempty (P ↪ Fin (#P + 1)) := Function.Embedding.nonempty_of_card_le (by simp)
  obtain ⟨code, hcode⟩ : ∃ code : Fin n → Fin (#P + 1), ∀ c ∈ P, ∀ c' ∈ P, code c = code c' → c = c' :=
    ⟨fun c => if h : c ∈ P then em ⟨c, h⟩ else ⟨0, Nat.succ_pos _⟩, fun c hc c' hc' q => by
      simp only [dite_eq_left hc, dite_eq_left hc'] at q
      exact congrArg Subtype.val (em.injective q)⟩
  -- The blocks y hold the coordinates in the sets `D l`, the address those in `Z 1`, and the row all others.
  let y (x : V n) (l : Pl) : V (#P + 1) := fun j => ∑ c ∈ D l x, if code c = j then x c else 0
  let row (x : V n) : V n := fun c => if c ∈ Z 1 x ∨ ∃ l, c ∈ D l x then 0 else x c
  let address (x : V n) : V n := fun c => if c ∈ Z 1 x then x c else 0
  have nP {c} (h : c ∈ P) : c ∉ P' := disjoint_left.1 dPP' h
  -- Changing coordinates in P or P' does not move the sets of either rule.
  have same {x x' : V n} {A : Finset (Fin n)} (hA : ∀ c ∈ A, c ∈ P ∨ c ∈ P') (q : ∀ c ∉ A, x c = x' c) :
      (∀ l, D l x = D l x') ∧ ∀ i, Z i x = Z i x' :=
    ⟨fun l => hD.reads l x x' fun c hc => q c fun h =>
      (hA c h).elim (disjoint_left.1 dRP hc) (disjoint_left.1 dRP' hc),
     fun i => hZ.reads i x x' fun c hc => q c fun h =>
      (hA c h).elim (disjoint_right.1 dPR' hc) (disjoint_left.1 dR'P' hc)⟩
  -- Each part records its own coordinates, and depends on no others.
  have block_apply (x l c) (hc : c ∈ D l x) : y x l (code c) = x c :=
    (sum_eq_single_of_mem c hc fun c' hc' ne => ite_eq_right fun q =>
      ne (hcode _ (hD.subset _ _ hc') _ (hD.subset _ _ hc) q)).trans (ite_eq_left rfl)
  have row_apply (x : V n) (c) (h : c ∉ P ∪ P') : row x c = x c := ite_eq_right fun q =>
    q.elim (fun q => h (mem_union_right _ (hZ.subset _ _ q))) fun ⟨l, q⟩ => h (mem_union_left _ (hD.subset _ _ q))
  have block_eq {x x' : V n} {l} (q : D l x = D l x') (q' : ∀ c ∈ D l x, x c = x' c) :
      y x l = y x' l := funext fun j => by
    show (∑ c ∈ D l x, if code c = j then x c else 0) = ∑ c ∈ D l x', if code c = j then x' c else 0
    rw [← q]
    exact sum_congr rfl fun c hc => by rw [q' c hc]
  have row_eq {x x' : V n} (q : ∀ l, D l x = D l x') (qz : Z 1 x = Z 1 x')
      (q' : ∀ c, ¬(c ∈ Z 1 x ∨ ∃ l, c ∈ D l x) → x c = x' c) : row x = row x' := funext fun c => by
    show (if c ∈ Z 1 x ∨ ∃ l, c ∈ D l x then 0 else x c) = if c ∈ Z 1 x' ∨ ∃ l, c ∈ D l x' then 0 else x' c
    simp only [← q, ← qz]
    by_cases h : c ∈ Z 1 x ∨ ∃ l, c ∈ D l x
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, q' c h]
  have address_eq {x x' : V n} (qz : Z 1 x = Z 1 x') (q' : ∀ c ∈ Z 1 x, x c = x' c) :
      address x = address x' := funext fun c => by
    show (if c ∈ Z 1 x then x c else 0) = if c ∈ Z 1 x' then x' c else 0
    rw [← qz]
    by_cases h : c ∈ Z 1 x
    · rw [ite_eq_left h, ite_eq_left h, q' c h]
    · rw [ite_eq_right h, ite_eq_right h]
  refine ⟨fun x => (address x, y x, row x), fun x x' e => ?_, fun l x x' q => ?_, fun x x' q => ?_, fun x x' q => ?_,
    fun x x' q => ?_⟩
  -- The map is injective: the row determines the sets, and every coordinate is then recorded in some part.
  · have e₁ : address x = address x' := congrArg Prod.fst e
    have e₂ : y x = y x' := congrArg (fun p : V n × (Pl → V (#P + 1)) × V n => p.2.1) e
    have e₃ : row x = row x' := congrArg (fun p : V n × (Pl → V (#P + 1)) × V n => p.2.2) e
    obtain ⟨sD, sZ⟩ := same (x := x) (x' := x') (A := P ∪ P') (fun c hc => mem_union.1 hc) fun c hc =>
      (row_apply x c hc).symm.trans ((congrFun e₃ c).trans (row_apply x' c hc))
    funext c
    by_cases hz : c ∈ Z 1 x
    · have a : address x c = x c := ite_eq_left hz
      have b : address x' c = x' c := ite_eq_left (sZ 1 ▸ hz)
      exact a.symm.trans ((congrFun e₁ c).trans b)
    by_cases hd : ∃ l, c ∈ D l x
    · obtain ⟨l, hl⟩ := hd
      exact (block_apply x l c hl).symm.trans ((congrFun (congrFun e₂ l) _).trans (block_apply x' l c (sD l ▸ hl)))
    · have a : row x c = x c := ite_eq_right fun q => q.elim hz hd
      have b : row x' c = x' c :=
        ite_eq_right fun q => q.elim (fun q => hz ((sZ 1).symm ▸ q)) fun ⟨l, q⟩ => hd ⟨l, (sD l).symm ▸ q⟩
      exact a.symm.trans ((congrFun e₃ c).trans b)
  -- Changing the coordinates in `D l` changes only block l.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inl (hD.subset _ _ hc)) q
    exact ⟨address_eq (sZ 1) fun c hc => q c fun h => nP (hD.subset _ _ h) (hZ.subset _ _ hc),
      row_eq sD (sZ 1) fun c hc => q c fun h => hc (.inr ⟨l, h⟩),
      fun l' ne => block_eq (sD l') fun c hc => q c (disjoint_left.1 (hD.disjoint x l' l ne) hc)⟩
  -- Changing those in `Z 0` changes only the row.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inr (hZ.subset _ _ hc)) q
    exact ⟨address_eq (sZ 1) fun c hc => q c (disjoint_left.1 (hZ.disjoint x 1 0 (by decide)) hc),
      funext fun l => block_eq (sD l) fun c hc => q c fun h => nP (hD.subset _ _ hc) (hZ.subset _ _ h)⟩
  -- Changing those in `Z 1` changes only the address.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inr (hZ.subset _ _ hc)) q
    exact ⟨funext fun l => block_eq (sD l) fun c hc => q c fun h => nP (hD.subset _ _ hc) (hZ.subset _ _ h),
      row_eq sD (sZ 1) fun c hc => q c fun h => hc (.inl h)⟩
  -- Changing those in G changes only the row.
  · exact ⟨address_eq (hZ.reads 1 x x' fun c hc => q c (disjoint_right.1 gR' hc))
        fun c hc => q c (disjoint_right.1 gP' (hZ.subset _ _ hc)),
      funext fun l => block_eq (hD.reads l x x' fun c hc => q c (disjoint_right.1 gR hc))
        fun c hc => q c (disjoint_right.1 gP (hD.subset _ _ hc))⟩

/-- Take at most 2^z rows with independent secrets, each of which errs with probability at most 2^-(z+1). More than J of
them err with probability at most 2^-J. -/
theorem pd_over {M Sec X : Type} [Finite M] [Finite Sec] [Nonempty Sec] (C : Finset X) (e : X → M) (inj : Set.InjOn e C)
    (E : Sec → Prop) {z : ℕ} (hE : (unif Sec).pr E ≤ 1 / 2 ^ (z + 1)) (hC : #C ≤ 2 ^ z) (J : ℕ) :
    ((unif (M → Sec)).pr fun ω => J < #(C.filter fun x => E (ω (e x)))) ≤ 1 / 2 ^ J := by
  -- Many independent events all happen with probability at most a power of their expected number.
  refine le_trans (Law.pr_mono _ fun ω h => ?_)
    ((pr_lt_card_le (Ω := fun _ : M => Sec) (fun _ σ => E σ) (C.image e) J).trans ?_)
  · refine h.trans_le (card_le_card_of_injOn e (fun x hx => ?_) fun x hx y hy q => ?_)
    · have := mem_filter.1 (mem_coe.1 hx)
      exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem e this.1, this.2⟩)
    · exact inj (mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).1) (mem_coe.2 (mem_filter.1 (mem_coe.1 hy)).1) q
  -- That number is at most 1/2.
  have le : ∑ _τ ∈ C.image e, (unif Sec).pr E ≤ 1 / 2 := by
    rw [sum_const, nsmul_eq_mul]
    have c : (#(C.image e) : ℝ) ≤ 2 ^ z := by exact_mod_cast card_image_le.trans hC
    refine (mul_le_mul c hE (Law.pr_nonneg ..) (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ]; field_simp
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Law.pr_nonneg ..) le _).trans ?_
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two J.le_succ)

/-- A subcube in the directions G has at most 2^#G points. -/
theorem pd_cube {n : ℕ} (G : Finset (Fin n)) (o : V n) : #(univ.filter fun x : V n => ∀ c ∉ G, x c = o c) ≤ 2 ^ #G := by
  refine (card_le_card_of_injOn (t := (univ : Finset (G → F2))) (fun x c => x c.1)
    (fun _ _ => mem_coe.2 (mem_univ _)) fun x hx y hy q => ?_).trans (by simp)
  funext c
  by_cases h : c ∈ G
  · exact congrFun q ⟨c, h⟩
  · exact ((mem_filter.1 (mem_coe.1 hx)).2 c h).trans ((mem_filter.1 (mem_coe.1 hy)).2 c h).symm

end NoisyParity
