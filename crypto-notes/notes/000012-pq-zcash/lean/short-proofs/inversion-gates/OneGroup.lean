import ZeroBitTest
set_option linter.unusedSectionVars false
open Finset
namespace LocalChallengeSteps
open Classical

/-! ## One group of section E as a box protocol -/

variable {F E K1 K2 V I C κ ρ ρ' : Type} [Field F] [Field E] [Field K1] [Field K2] [CharP E 2] [CharP K1 2] [CharP K2 2]
  [Algebra F E] [Algebra F K1] [Algebra E K2] [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype I] [Fintype C] [Fintype κ] [Fintype ρ] [Fintype ρ'] [Fintype K2]

/-- The public data. V holds the committed vectors. s, t and b read the arrays s', t' and the zero bits, each a linear part and
a constant, and m reads the second mask. The other maps lay vectors and arrays out as rows. Keys of the first hash are g(κ). -/
structure Data (F E K1 K2 V I C κ ρ ρ' : Type) [Field F] [Field E] [Field K1] [Field K2]
    [Algebra F E] [Algebra F K1] [Algebra E K2] [AddCommGroup V] where
  (s t b : (V →+ (I → E)) × (I → E))
  m : V →+ K2
  y : E
  x : K1
  hx : x ≠ 0 ∧ x ≠ 1
  g : κ → K1
  hg : Function.Injective g
  lay : V →+ (Option ρ → K1)
  hlay : Function.Injective lay
  rows : (I → F) →ₗ[F] (Option ρ → K1)
  hrows : Function.Injective rows
  out : K1 →ₗ[F] (C → F)
  hout : Function.Injective out
  blk : (C → E) →ₗ[E] (Option ρ' → K2)
  hblk : Function.Injective blk

/-- The unkeyed row plus the keyed rows. -/
noncomputable def keyed (A : Type) {K ρ : Type} [Field A] [Field K] [Algebra A K] [Fintype ρ] (k : ρ → K) : (Option ρ → K) →ₗ[A] K where
  toFun u := u none + ∑ r, k r * u (some r)
  map_add' u v := by simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
  map_smul' a u := by simp [smul_add, Finset.smul_sum]

namespace Data
variable (G : Data F E K1 K2 V I C κ ρ ρ')

def app (φ : (V →+ (I → E)) × (I → E)) (U : V) : I → E := φ.1 U + φ.2
/-- The error array; U is valid if it vanishes. -/
def er (U : V) : I → E := app G.s U * app G.t U + 1 + G.y • app G.b U
/-- The first hash. -/
noncomputable def hash1 (k : ρ → κ) (U : V) : K1 := keyed F (G.g ∘ k) (G.lay U)
/-- Stage 1 of the second hash: the keyed sum of rows, an F-linear map, applied to arrays over E. -/
noncomputable def stage1 (k : ρ → κ) : (I → E) →ₗ[E] (C → E) :=
  Matrix.mulVecLin ((LinearMap.toMatrix' (G.out ∘ₗ keyed F (G.g ∘ k) ∘ₗ G.rows)).map (algebraMap F E))
/-- The second hash. -/
noncomputable def hash2 (k : ρ → κ) (h : ρ' → K2) : (I → E) →ₗ[E] K2 := keyed E h ∘ₗ G.blk ∘ₗ G.stage1 k
end Data

/-- A leaf of a tree is a pair of bits. -/
abbrev Leaf := Bool → Bool
def sel {M : Type} [Zero M] (c : Bool) (v : M) : M := if c then v else 0
/-- The first message: four boxes and a correction for each tree. -/
abbrev Msg1 (V : Type) (n : ℕ) := (Fin n → Leaf → Option V) × (Fin n → V)

variable {n : ℕ}
/-- The verifier's q_{ji}. The box at Δ j has coefficient zero. -/
def qv (m : Msg1 V n) (Δ : Fin n → Leaf) (j : Fin n) (i : Bool) : V :=
  sel (Δ j i) (m.2 j) + ∑ a, sel (xor (a i) (Δ j i)) ((m.1 j a).getD 0)
def merged (e : Fin n → Bool → E) (Δ : Fin n → Leaf) : E := ∑ j, ∑ i, sel (Δ j i) (e j i)
def mergeLin {M : Type} [AddCommGroup M] [Module E M] (e : Fin n → Bool → E) (φ : V →+ M) (q : Fin n → Bool → V) : M :=
  ∑ j, ∑ i, e j i • φ (q j i)

/-- The verifier: no opened box is empty, and both checks hold. -/
def Data.Check (G : Data F E K1 K2 V I C κ ρ ρ') (e : Fin n → Bool → E) (m : Msg1 V n) (k : ρ → κ) (R : K1 × (Fin n → K1))
    (h : ρ' → K2) (A : K2 × K2) (Δ : Fin n → Leaf) : Prop :=
  let q := qv m Δ
  let D := merged e Δ
  let Q := fun φ : (V →+ (I → E)) × (I → E) => mergeLin e φ.1 q + D • φ.2
  (∀ j a, a ≠ Δ j → m.1 j a ≠ none) ∧
  (∀ j, R.2 j = G.hash1 k (q j false) + G.x * G.hash1 k (q j true) + (sel (Δ j false) 1 + G.x * sel (Δ j true) 1) * R.1) ∧
  A.1 = G.hash2 k h (Q G.s * Q G.t + D ^ 2 • 1 + (G.y * D) • Q G.b) + mergeLin e G.m q + D • A.2

/-- The vector that tree j holds, and its v_{ji}. -/
def held (m : Msg1 V n) (j : Fin n) : V := m.2 j + ∑ a, (m.1 j a).getD 0
def vv (m : Msg1 V n) (j : Fin n) (i : Bool) : V := ∑ a, sel (a i) ((m.1 j a).getD 0)
def Full (m : Msg1 V n) (j : Fin n) : Prop := ∀ a, m.1 j a ≠ none

theorem two_V (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem qv_eq (m : Msg1 V n) (Δ : Fin n → Leaf) (j : Fin n) (i : Bool) : qv m Δ j i = vv m j i + sel (Δ j i) (held m j) := by
  unfold qv vv held
  cases Δ j i
  · simp [sel]
  · have : ∀ a : Leaf, sel (xor (a i) true) ((m.1 j a).getD 0) = sel (a i) ((m.1 j a).getD 0) + (m.1 j a).getD 0 := by
      intro a; cases a i <;> simp [sel, two_V]
    simp only [this, sum_add_distrib]
    simp only [sel, if_true]; abel

theorem map_sel {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (c : Bool) (v : M) : f (sel c v) = sel c (f v) := by
  cases c <;> simp [sel]

theorem mergeLin_vole {M : Type} [AddCommGroup M] [Module E M] (e : Fin n → Bool → E) (φ : V →+ M) (v : Fin n → Bool → V) (U : V)
    (Δ : Fin n → Leaf) : mergeLin e φ (fun j i => v j i + sel (Δ j i) U) = mergeLin e φ v + merged e Δ • φ U := by
  simp only [mergeLin, merged, map_add, smul_add, sum_add_distrib, Finset.sum_smul, map_sel]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  cases Δ j i <;> simp [sel]

namespace Data
variable (G : Data F E K1 K2 V I C κ ρ ρ')

/-- Lemma 15(a): on a VOLE for U, the second check is a quadratic in D with leading coefficient the hashed error. -/
theorem second_check (e : Fin n → Bool → E) (k : ρ → κ) (h : ρ' → K2) (v : Fin n → Bool → V) (U : V) (Δ : Fin n → Leaf) :
    let q := fun j i => v j i + sel (Δ j i) U
    let D := merged e Δ
    let Q := fun φ : (V →+ (I → E)) × (I → E) => mergeLin e φ.1 q + D • φ.2
    G.hash2 k h (Q G.s * Q G.t + D ^ 2 • 1 + (G.y * D) • Q G.b) + mergeLin e G.m q
      = G.hash2 k h (G.er U) * algebraMap E K2 D ^ 2
        + (G.hash2 k h (app G.s U * mergeLin e G.t.1 v + app G.t U * mergeLin e G.s.1 v + G.y • mergeLin e G.b.1 v) + G.m U)
          * algebraMap E K2 D + (G.hash2 k h (mergeLin e G.s.1 v * mergeLin e G.t.1 v) + mergeLin e G.m v) := by
  intro q D Q
  have e1 : Q G.s * Q G.t + D ^ 2 • 1 + (G.y * D) • Q G.b = D ^ 2 • G.er U
      + D • (app G.s U * mergeLin e G.t.1 v + app G.t U * mergeLin e G.s.1 v + G.y • mergeLin e G.b.1 v)
      + mergeLin e G.s.1 v * mergeLin e G.t.1 v := by
    simp only [Q, q, mergeLin_vole, er, app]
    funext i
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, D]
    ring
  have e2 : mergeLin e G.m q = mergeLin e G.m v + D • G.m U := mergeLin_vole e G.m v U Δ
  rw [e1, e2, map_add, map_add, map_smul, map_smul]
  generalize G.hash2 k h (app G.s U * mergeLin e G.t.1 v + app G.t U * mergeLin e G.s.1 v + G.y • mergeLin e G.b.1 v) = z
  simp only [Algebra.smul_def, map_pow]
  ring

theorem hash1_add (k : ρ → κ) (u v : V) : G.hash1 k (u + v) = G.hash1 k u + G.hash1 k v := by simp [hash1]
theorem hash1_sel (k : ρ → κ) (c : Bool) (v : V) : G.hash1 k (sel c v) = sel c 1 * G.hash1 k v := by
  cases c <;> simp [hash1, sel]

theorem keyed_frac {A K κ ρ : Type} [Field A] [Field K] [Algebra A K] [Fintype κ] [Nonempty κ] [Fintype ρ] (g : κ → K)
    (hg : Function.Injective g) (u : Option ρ → K) (hu : u ≠ 0) :
    frac (fun k : ρ → κ => keyed A (g ∘ k) u = 0) ≤ 1 / Fintype.card κ := by
  have := lin_hash g hg (u none) (fun r => u (some r)) (by
    by_contra hn
    rw [not_or, not_not, not_not] at hn
    exact hu (funext fun o => by cases o; exacts [hn.1, congrFun hn.2 _]))
  unfold frac
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos), one_mul]
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 this |>.trans (le_of_eq ?_))
  · push_cast; congr 3
  · congr

theorem frac_mono {α : Type} {i : Fintype α} {p q : α → Prop} (h : ∀ x, p x → q x) : frac p ≤ frac q := by
  unfold frac; gcongr with x; exact h x

theorem frac_union {α β : Type} {i : Fintype α} (s : Finset β) (p : β → α → Prop) (ε : ℝ) (h : ∀ b ∈ s, frac (p b) ≤ ε) :
    frac (fun x => ∃ b ∈ s, p b x) ≤ s.card * ε := by
  refine le_trans ?_ (sum_le_card_nsmul s _ ε h |>.trans (by rw [nsmul_eq_mul]))
  unfold frac
  rw [← sum_div, ← Nat.cast_sum]
  gcongr
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro x hx
  simpa using hx

theorem stage1_frac [Nonempty κ] (a : I → E) (ha : a ≠ 0) : frac (fun k : ρ → κ => G.stage1 k a = 0) ≤ 1 / Fintype.card κ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F E, φ (a i) ≠ 0 := by
    by_contra hn
    exact hi ((Module.forall_dual_apply_eq_zero_iff F (a i)).1 (by simpa using hn))
  refine (frac_mono fun k hk => ?_).trans (keyed_frac (A := F) G.g G.hg (G.rows (φ ∘ a)) fun h0 => hφ ?_)
  · apply G.hout
    rw [map_zero]
    show (G.out ∘ₗ keyed F (G.g ∘ k) ∘ₗ G.rows) (φ ∘ a) = 0
    rw [← LinearMap.toMatrix'_mulVec]
    funext c
    have := congrArg φ (congrFun hk c)
    simpa [stage1, Matrix.mulVec, dotProduct, ← Algebra.smul_def] using this
  · exact congrFun (G.hrows (h0.trans (map_zero _).symm)) i

/-- After the first key: the hash separates the vectors of full trees, and stage 1 keeps their errors. -/
def Doomed1 (m : Msg1 V n) (k : ρ → κ) : Prop :=
  (∀ j j', Full m j → Full m j' → G.hash1 k (held m j) = G.hash1 k (held m j') → held m j = held m j') ∧
  ∀ j, Full m j → G.stage1 k (G.er (held m j)) ≠ 0
/-- After the second key: a full tree that matches R has a nonzero hashed error. -/
def Doomed2 (m : Msg1 V n) (k : ρ → κ) (R : K1) (h : ρ' → K2) : Prop :=
  G.Doomed1 m k ∧ ∀ j, Full m j → G.hash1 k (held m j) = R → G.hash2 k h (G.er (held m j)) ≠ 0

theorem first_key [Nonempty κ] (hn : n ≤ 8) (m : Msg1 V n) (hm : ∀ j, Full m j → G.er (held m j) ≠ 0) :
    frac (fun k => ¬ G.Doomed1 m k) ≤ 36 / Fintype.card κ := by
  let s : Finset (Fin n × Fin n) := univ.filter fun p => p.1 ≤ p.2
  let p : Fin n × Fin n → (ρ → κ) → Prop := fun x k =>
    if x.1 = x.2 then Full m x.1 ∧ G.stage1 k (G.er (held m x.1)) = 0
    else held m x.1 ≠ held m x.2 ∧ G.hash1 k (held m x.1 - held m x.2) = 0
  have hs : s.card ≤ 36 := by
    have : s.card = (univ.filter fun p : Fin n × Fin n => p.1.val ≤ p.2.val).card := by congr
    rw [this]; interval_cases n <;> decide
  have hc : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  refine (frac_mono (q := fun k => ∃ x ∈ s, p x k) fun k hk => ?_).trans ((frac_union s p (1 / Fintype.card κ) fun x _ => ?_).trans ?_)
  · have sub : ∀ u v, G.hash1 k u = G.hash1 k v → G.hash1 k (u - v) = 0 := fun u v h => by
      simp only [hash1, map_sub] at h ⊢; exact sub_eq_zero.2 h
    by_contra hn
    refine hk ⟨fun j j' _ _ h => ?_, fun j hj h => hn ⟨(j, j), by simp [s], by simp [p, hj, h]⟩⟩
    by_contra hne
    have hjj : j ≠ j' := fun e => hne (by rw [e])
    rcases le_total j j' with l | l
    · exact hn ⟨(j, j'), by simp [s, l], by simp [p, hjj, hne, sub _ _ h]⟩
    · exact hn ⟨(j', j), by simp [s, l], by simp [p, hjj.symm, Ne.symm hne, sub _ _ h.symm]⟩
  · simp only [p]
    split_ifs with h
    · by_cases hf : Full m x.1
      · exact (frac_mono fun k hk => hk.2).trans (G.stage1_frac _ (hm _ hf))
      · simp [frac, hf]
    · by_cases hf : held m x.1 = held m x.2
      · simp [frac, hf]
      · exact (frac_mono fun k hk => hk.2).trans (keyed_frac (A := F) G.g G.hg _ fun h0 =>
          hf (sub_eq_zero.1 (G.hlay (h0.trans (map_zero _).symm))))
  · rw [mul_one_div]; gcongr; exact_mod_cast hs

theorem second_key (m : Msg1 V n) (k : ρ → κ) (hd : G.Doomed1 m k) (R : K1) :
    frac (fun h => ¬ G.Doomed2 m k R h) ≤ 1 / Fintype.card K2 := by
  by_cases hj : ∃ j, Full m j ∧ G.hash1 k (held m j) = R
  · obtain ⟨j, hj, hR⟩ := hj
    refine (frac_mono fun h hh => ?_).trans (keyed_frac (A := E) id Function.injective_id (G.blk (G.stage1 k (G.er (held m j))))
      fun h0 => hd.2 j hj (G.hblk (h0.trans (map_zero _).symm)))
    by_contra hn
    refine hh ⟨hd, fun j' hj' hR' => ?_⟩
    rw [hd.1 j' j hj' hj (hR'.trans hR.symm)]
    exact hn
  · have : ∀ h, G.Doomed2 m k R h := fun h => ⟨hd, fun j a b => absurd ⟨j, a, b⟩ hj⟩
    simp [frac, this]

/-- A tree that is not full, or whose vector does not hash to R, passes at one leaf only. -/
theorem bad_tree (e : Fin n → Bool → E) (m : Msg1 V n) (k : ρ → κ) (R : K1 × (Fin n → K1)) (h : ρ' → K2) (A : K2 × K2)
    (Δ Δ' : Fin n → Leaf) (h1 : G.Check e m k R h A Δ) (h2 : G.Check e m k R h A Δ') (j : Fin n)
    (hj : ¬ (Full m j ∧ G.hash1 k (held m j) = R.1)) : Δ j = Δ' j := by
  by_cases hf : Full m j
  · have hne : G.hash1 k (held m j) + R.1 ≠ 0 := fun e => hj ⟨hf, CharTwo.add_eq_zero.1 e⟩
    have a := h1.2.1 j
    have b := h2.2.1 j
    simp only [qv_eq, hash1_add, hash1_sel] at a b
    have c : (sel (Δ j false) 1 + G.x * sel (Δ j true) 1 : K1) = sel (Δ' j false) 1 + G.x * sel (Δ' j true) 1 :=
      mul_right_cancel₀ hne (by linear_combination b - a)
    have x0 := G.hx.1
    have x1 := G.hx.2
    have x2 : (1 : K1) + G.x ≠ 0 := fun e => x1 (CharTwo.add_eq_zero.1 e).symm
    funext i
    revert c
    cases i <;> cases Δ j false <;> cases Δ j true <;> cases Δ' j false <;> cases Δ' j true <;>
      simp [sel, x0, x1, x2, x0.symm, x1.symm, x2.symm]
  · obtain ⟨a, ha⟩ := not_forall.1 hf
    have a1 : a = Δ j := by by_contra hn; exact ha (h1.1 j a hn)
    have a2 : a = Δ' j := by by_contra hn; exact ha (h2.1 j a hn)
    exact a1.symm.trans a2

theorem last_challenge (e : Fin n → Bool → E) (he : Function.Injective (merged e)) (m : Msg1 V n) (k : ρ → κ)
    (R : K1 × (Fin n → K1)) (h : ρ' → K2) (hd : G.Doomed2 m k R.1 h) (A : K2 × K2) :
    (univ.filter (G.Check e m k R h A)).card ≤ 2 := by
  rcases (univ.filter (G.Check e m k R h A)).eq_empty_or_nonempty with h0 | ⟨Δ0, h0⟩
  · simp [h0]
  have h0 := (mem_filter.1 h0).2
  by_cases hj : ∃ j, Full m j ∧ G.hash1 k (held m j) = R.1
  · obtain ⟨j0, hj0, hR⟩ := hj
    set v : Fin n → Bool → V := fun j i => qv m Δ0 j i + sel (Δ0 j i) (held m j0) with hv
    refine last_coin_two _ (fun Δ => algebraMap E K2 (merged e Δ)) (((algebraMap E K2).injective.comp he).injOn) _
      (G.hash2 k h (app G.s (held m j0) * mergeLin e G.t.1 v + app G.t (held m j0) * mergeLin e G.s.1 v + G.y • mergeLin e G.b.1 v)
        + G.m (held m j0) + A.2) (G.hash2 k h (mergeLin e G.s.1 v * mergeLin e G.t.1 v) + mergeLin e G.m v - A.1)
      (hd.2 j0 hj0 hR) fun Δ hΔ => ?_
    have hΔ := (mem_filter.1 hΔ).2
    have q : qv m Δ = fun j i => v j i + sel (Δ j i) (held m j0) := by
      funext j i
      by_cases hb : Full m j ∧ G.hash1 k (held m j) = R.1
      · simp only [hv, qv_eq, hd.1.1 j j0 hb.1 hj0 (hb.2.trans hR.symm)]
        rw [add_assoc (vv m j i), two_V, add_zero]
      · simp only [hv, qv_eq, G.bad_tree e m k R h A Δ Δ0 hΔ h0 j hb]
        rw [add_assoc, two_V, add_zero]
    have c := hΔ.2.2
    have s := G.second_check e k h v (held m j0) Δ
    simp only [q] at c
    simp only at s
    rw [s, Algebra.smul_def (merged e Δ) A.2] at c
    linear_combination -c
  · refine (card_le_one.2 fun a ha b hb => funext fun j => ?_).trans one_le_two
    exact G.bad_tree e m k R h A a b (mem_filter.1 ha).2 (mem_filter.1 hb).2 j fun x => hj ⟨j, x⟩

/-- **Lemma 15(b).** One group of n ≤ 8 trees has round errors 36/|κ|, 1/|K2| and 2/4^n. The extractor tests the vectors that
the full trees hold. -/
noncomputable def oneGroup [Nonempty κ] (hn : n ≤ 8) (e : Fin n → Bool → E) (he : Function.Injective (merged e)) :
    RBR (fun U => G.er U = 0) where
  S := Option ((Msg1 V n × (ρ → κ)) × Option ((K1 × (Fin n → K1)) × (ρ' → K2)))
  M := Msg1 V n ⊕ (K1 × (Fin n → K1))
  C := Sum.elim (fun _ => ρ → κ) fun _ => ρ' → K2
  ML := K2 × K2
  L := Fin n → Leaf
  A := Unit
  fC := fun m => match m with | .inl _ => inferInstanceAs (Fintype (ρ → κ)) | .inr _ => inferInstanceAs (Fintype (ρ' → K2))
  init := none
  allowed := fun s m => match s, m with | none, .inl _ => True | some (_, none), .inr _ => True | _, _ => False
  step := fun s m => match m with
    | .inl m => fun k => some ((m, k), none)
    | .inr R => fun h => s.map fun x => (x.1, some (R, h))
  ready := fun s => ∃ x y, s = some (x, some y)
  accept := fun s A Δ _ => ∃ x y, s = some (x, some y) ∧ G.Check e x.1 x.2 y.1 y.2 A Δ
  doomed := fun s => match s with
    | none => True | some (x, none) => G.Doomed1 x.1 x.2 | some (x, some y) => G.Doomed2 x.1 x.2 y.1.1 y.2
  doomedL := fun s A Δ => ¬ ∃ x y, s = some (x, some y) ∧ G.Check e x.1 x.2 y.1 y.2 A Δ
  err := fun _ m => match m with | .inl _ => 36 / Fintype.card κ | .inr _ => 1 / Fintype.card K2
  errL := 2 / 4 ^ n
  ext := fun _ m => match m with
    | .inl m => if h : ∃ j, Full m j ∧ G.er (held m j) = 0 then held m h.choose else 0
    | .inr _ => 0
  extL := fun _ _ => 0
  h0 := trivial
  hin := by
    rintro (_ | ⟨x, _ | y⟩) (m | R) hd ha h <;> try exact ha.elim
    · by_cases hj : ∃ j, Full m j ∧ G.er (held m j) = 0
      · simp only [dif_pos hj]; exact hj.choose_spec.2
      · exact absurd h (not_lt.2 (G.first_key hn m fun j a b => hj ⟨j, a, b⟩))
    · exact absurd h (not_lt.2 (G.second_key x.1 x.2 hd R.1))
  hlast := by
    rintro _ A hd ⟨x, y, rfl⟩ h
    refine absurd h (not_lt.2 ?_)
    have := G.last_challenge e he x.1 x.2 y.1 y.2 hd A
    unfold frac
    rw [show (Fintype.card (Fin n → Leaf) : ℝ) = 4 ^ n by simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 this)
    congr 2; ext Δ
    simp only [mem_filter, mem_univ, true_and, not_not]
    exact ⟨fun ⟨_, _, h, c⟩ => by cases h; exact c, fun c => ⟨_, _, rfl, c⟩⟩
  hfin := fun _ _ _ _ h => h

/-- **Lemma 15(a), completeness.** For a valid U and any vectors r in the boxes, the prover's messages pass. -/
theorem oneGroup_complete (e : Fin n → Bool → E) (U : V) (hU : G.er U = 0) (r : Fin n → Leaf → V) (k : ρ → κ) (h : ρ' → K2)
    (Δ : Fin n → Leaf) :
    let m : Msg1 V n := (fun j a => some (r j a), fun j => U + ∑ a, r j a)
    let v := vv m
    G.Check e m k (G.hash1 k U, fun j => G.hash1 k (v j false) + G.x * G.hash1 k (v j true)) h
      (G.hash2 k h (mergeLin e G.s.1 v * mergeLin e G.t.1 v) + mergeLin e G.m v,
       G.hash2 k h (app G.s U * mergeLin e G.t.1 v + app G.t U * mergeLin e G.s.1 v + G.y • mergeLin e G.b.1 v) + G.m U) Δ := by
  intro m v
  have q : qv m Δ = fun j i => v j i + sel (Δ j i) U := by
    funext j i
    rw [qv_eq]
    simp only [held, m, Option.getD_some, add_assoc, two_V, add_zero, v]
  refine ⟨fun _ _ _ => by simp [m], fun j => ?_, ?_⟩
  · simp only [q, hash1_add, hash1_sel]
    linear_combination (-(sel (Δ j false) 1 + G.x * sel (Δ j true) 1) * G.hash1 k U) * (CharTwo.two_eq_zero : (2 : K1) = 0)
  · have s := G.second_check e k h v U Δ
    simp only [q]
    simp only at s
    rw [s, hU, map_zero, Algebra.smul_def (merged e Δ)]
    linear_combination (-(algebraMap E K2 (merged e Δ)) * (G.hash2 k h (app G.s U * mergeLin e G.t.1 v
      + app G.t U * mergeLin e G.s.1 v + G.y • mergeLin e G.b.1 v) + G.m U)) * (CharTwo.two_eq_zero : (2 : K2) = 0)

/-- Eight groups of 8 trees and one of 5. -/
def trees (g : Fin 9) : ℕ := if g = 0 then 5 else 8
theorem trees_le (g : Fin 9) : trees g ≤ 8 := by unfold trees; split_ifs <;> omega

/-- The nine groups of section E under local challenges, in any schedule: with 2^136 keys and |K2| = 2^128, a prover that makes
qi inner and ql last queries wins with probability at most qi/2^128 + ql/2^129. -/
theorem nine_groups [Nonempty κ] (hκ : Fintype.card κ = 2 ^ 136) (hK : Fintype.card K2 = 2 ^ 128)
    (e : ∀ g, Fin (trees g) → Bool → E) (he : ∀ g, Function.Injective (merged (e g)))
    (sched : (∀ g, (G.oneGroup (trees_le g) (e g) (he g)).S) → Fin 9 → Prop)
    (T : Adv (compose (fun g => G.oneGroup (trees_le g) (e g) (he g)) sched)) (qi ql : ℕ) (hT : Bd T qi ql) :
    win T {fun _ => none} ≤ qi / 2 ^ 128 + ql / 2 ^ 129 := by
  have e0 : ∀ g, (G.oneGroup (trees_le g) (e g) (he g)).errL = 2 / 4 ^ trees g := fun g => rfl
  have := local_challenge_bound (fun g => G.oneGroup (trees_le g) (e g) (he g)) sched (1 / 2 ^ 128) (by positivity)
    (fun g => by rw [e0]; positivity) (fun g s m _ => by
      rcases m with m | m
      · show (36:ℝ) / (Fintype.card κ : ℕ) ≤ _
        rw [hκ]; norm_num
      · show (1:ℝ) / (Fintype.card K2 : ℕ) ≤ _
        rw [hK]; norm_num) T qi ql hT
  refine this.trans (le_of_eq ?_)
  simp only [e0]
  rw [Fin.prod_univ_succ, prod_congr rfl fun (i : Fin 8) _ => by rw [trees, if_neg (Fin.succ_ne_zero i)]]
  simp only [trees, if_true, prod_const, card_univ, Fintype.card_fin]
  ring
end Data

theorem inj_of_finrank {A M N : Type} [Field A] [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    [Module.Finite A M] [Module.Finite A N] (h : Module.finrank A M ≤ Module.finrank A N) :
    ∃ f : M →ₗ[A] N, Function.Injective f :=
  finrank_le_iff_exists_linearMap.1 h

theorem finrank_gf (a r : ℕ) (ha : a ≠ 0) (hr : r ≠ 0) [Algebra (GaloisField 2 a) (GaloisField 2 (a * r))] :
    Module.finrank (GaloisField 2 a) (GaloisField 2 (a * r)) = r := by
  have := Module.natCard_eq_pow_finrank (K := GaloisField 2 a) (V := GaloisField 2 (a * r))
  rw [GaloisField.card 2 _ (mul_ne_zero ha hr), GaloisField.card 2 _ ha, ← pow_mul] at this
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) (Nat.pow_right_injective le_rfl this)).symm

theorem gf_alg (a r : ℕ) (ha : a ≠ 0) (hr : r ≠ 0) : Nonempty (Algebra (GaloisField 2 a) (GaloisField 2 (a * r))) := by
  obtain ⟨f⟩ : Nonempty (GaloisField 2 a →ₐ[ZMod 2] GaloisField 2 (a * r)) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 ha, GaloisField.finrank 2 (mul_ne_zero ha hr)]; exact dvd_mul_right _ _)
  exact ⟨f.toRingHom.toAlgebra⟩

/-- Section E's sizes: fields of 8, 16, 256 and 128 bits, vectors of 3,136 bits, arrays of 10 by 32, twelve keys of 136 bits
and three in K2. The layouts exist for any maps s, t, b and m. -/
theorem data_exists : ∃ (_ : Algebra (GaloisField 2 8) (GaloisField 2 (8 * 2))) (_ : Algebra (GaloisField 2 8) (GaloisField 2 (8 * 32)))
    (_ : Algebra (GaloisField 2 (8 * 2)) (GaloisField 2 (8 * 2 * 8))), ∀ s t b m y,
    ∃ G : Data (GaloisField 2 8) (GaloisField 2 (8 * 2)) (GaloisField 2 (8 * 32)) (GaloisField 2 (8 * 2 * 8))
      (Fin 3136 → ZMod 2) (Fin 10 × Fin 32) (Fin 32) (Fin 136 → Bool) (Fin 12) (Fin 3),
      G.s = s ∧ G.t = t ∧ G.b = b ∧ G.m = m ∧ G.y = y := by
  obtain ⟨a1⟩ := gf_alg 8 2 (by norm_num) (by norm_num)
  obtain ⟨a2⟩ := gf_alg 8 32 (by norm_num) (by norm_num)
  obtain ⟨a3⟩ := gf_alg (8 * 2) 8 (by norm_num) (by norm_num)
  refine ⟨a1, a2, a3, fun s t b m y => ?_⟩
  have r2 := finrank_gf 8 32 (by norm_num) (by norm_num)
  have r3 := finrank_gf (8 * 2) 8 (by norm_num) (by norm_num)
  letI : Fintype (GaloisField 2 (8 * 32)) := Fintype.ofFinite _
  have c : Fintype.card (GaloisField 2 (8 * 32)) = 2 ^ (8 * 32) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 _ (by norm_num)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 136 → Bool) (β := GaloisField 2 (8 * 32)) (by rw [c]; simp)
  obtain ⟨x, hx⟩ : ∃ x : GaloisField 2 (8 * 32), x ∉ ({0, 1} : Finset _) :=
    exists_mem_notMem_of_card_lt_card (s := {0, 1}) (t := univ) (card_le_two.trans_lt (by rw [card_univ, c]; norm_num))
      |>.imp fun _ h => h.2
  obtain ⟨l, hl⟩ := inj_of_finrank (A := ZMod 2) (M := Fin 3136 → ZMod 2) (N := Option (Fin 12) → GaloisField 2 (8 * 32))
    (by simp [Module.finrank_pi_fintype, GaloisField.finrank 2 (n := 8 * 32) (by norm_num)])
  obtain ⟨r, hr⟩ := inj_of_finrank (A := GaloisField 2 8) (M := Fin 10 × Fin 32 → GaloisField 2 8)
    (N := Option (Fin 12) → GaloisField 2 (8 * 32)) (by simp [Module.finrank_pi_fintype, r2])
  obtain ⟨o, ho⟩ := inj_of_finrank (A := GaloisField 2 8) (M := GaloisField 2 (8 * 32)) (N := Fin 32 → GaloisField 2 8) (by simp [r2])
  obtain ⟨k, hk⟩ := inj_of_finrank (A := GaloisField 2 (8 * 2)) (M := Fin 32 → GaloisField 2 (8 * 2))
    (N := Option (Fin 3) → GaloisField 2 (8 * 2 * 8)) (by simp [Module.finrank_pi_fintype, r3])
  exact ⟨⟨s, t, b, m, y, x, by simpa using hx, g, g.injective, l.toAddMonoidHom, hl, r, hr, o, ho, k, hk⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Elements e_{ji} that are independent over GF(2) make the merged challenge injective, and 16 of them exist in E. -/
theorem merge_exists (hn : n ≤ 8) : ∃ e : Fin n → Bool → GaloisField 2 (8 * 2), Function.Injective (merged e) := by
  obtain ⟨f, hf⟩ := inj_of_finrank (A := ZMod 2) (M := Fin n × Bool → ZMod 2) (N := GaloisField 2 (8 * 2))
    (by simp [GaloisField.finrank 2 (n := 8 * 2) (by norm_num)]; omega)
  refine ⟨fun j i => f (Pi.single (j, i) 1), fun a b h => ?_⟩
  have e : ∀ Δ : Fin n → Leaf, merged (fun j i => f (Pi.single (j, i) 1)) Δ = f fun p => sel (Δ p.1 p.2) 1 := by
    intro Δ
    rw [← univ_sum_single (fun p : Fin n × Bool => (sel (Δ p.1 p.2) 1 : ZMod 2)), map_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    cases Δ j i <;> simp [sel]
  rw [e, e] at h
  funext j i
  have := congrFun (hf h) (j, i)
  revert this
  cases a j i <;> cases b j i <;> simp [sel]
end LocalChallengeSteps
#print axioms LocalChallengeSteps.Data.second_check
#print axioms LocalChallengeSteps.Data.oneGroup
#print axioms LocalChallengeSteps.Data.oneGroup_complete
#print axioms LocalChallengeSteps.Data.nine_groups
#print axioms LocalChallengeSteps.data_exists
#print axioms LocalChallengeSteps.merge_exists
