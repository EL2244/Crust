import Mathlib
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.SchemeSecurity.Background.Translation.HardSumsAndProducts
import BlockCiphers.SchemeSecurity.Encryption.FromTablesAndHints
import ThreeXors.ThreeObjects.HintProblem.LabelsFromOutputBlocks

/-! Hinting generators (`hardAt_of_hinting`) and ciphers with key-dependent-message security for projections
(`hardAt_of_kdm`), of any depth, give a hard hint problem. In both cases, for each value of the bit to be guessed, a
mixture of instances is indistinguishable from one and the same distribution. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

variable {m p : ℕ}

def cons (b : F2) (x : V m) : V (m + 1) := Fin.cases b x
theorem hasCirc_labels {G : (Fin p ⊕ Fin m → F2) → Option (Fin m) × Fin m → F2} {T : ℕ} (h : HasCirc G T) :
    HasCirc (labels G) T :=
  IsProj.comp_circ (g := fun (y : Option (Fin m) × Fin m → F2) (v : Fin (m + 1)) (j : Fin m) => y (op v, j)) (by fun_prop)
    (h.comp_proj (f := fun q : V p × V (m + 1) => Sum.elim q.1 fun i => q.2 i.succ) (by fun_prop))

/-- The first row followed by the remaining rows. -/
def rows {P : Type} (q : (F2 → P) × (Fin m → F2 → P)) : Fin (m + 1) → F2 → P := Fin.cases q.1 q.2

theorem law_rows {P : Type} [Finite P] [Nonempty P] : law (rows (m := m) (P := P)) = unif _ :=
  law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun U => (U 0, fun i => U i.succ), fun _ => rfl,
    fun U => funext fun v => Fin.cases rfl (fun _ => rfl) v⟩)

abbrev View (p m : ℕ) : Type := Fin p ⊕ Fin m ⊕ Fin m × F2 × Fin m → F2

def arrange (b : F2) (u : F2 → V m) (y : View p m) : V p × (Fin (m + 1) → F2 → V m) :=
  (fun i => y (.inl i), rows (fun b' j => if b' = b then y (.inr (.inl j)) else u b' j,
    fun i b' j => y (.inr (.inr (i, b', j)))))

theorem isProj_arrange (b : F2) (u : F2 → V m) : IsProj (arrange (p := p) b u) := by
  refine .prodMk (by fun_prop) (.pi fun v => ?_)
  refine Fin.cases ?_ (fun i => ?_) v
  · change IsProj fun (y : View p m) b' j => if b' = b then y (.inr (.inl j)) else u b' j
    fun_prop
  · change IsProj fun (y : View p m) b' j => y (.inr (.inr (i, b', j)))
    fun_prop

theorem hinting_not_solved {G : (Fin p ⊕ Fin m → F2) → Option (Fin m) × Fin m → F2} {S Z : ℕ} {η : ℝ}
    (h : ThreeXors.Hinting G S) (hZ : Z ≤ S) (lt : 1 / (S : ℝ) < η) : ¬Solved (labels G) 0 Z η := by
  have full := (ThreeXors.full_bits p).pairs ((ThreeXors.full_bits m).pairs (((ThreeXors.full_bits m).tuples 2).tuples m))
  have sec := (ThreeXors.Split.ind_iff (Ω := V p × V m × (Fin m → F2 → V m)) (Ω' := V p × V m × (Fin m → F2 → V m))
    (κ := Fin p ⊕ Fin m ⊕ Fin m × F2 × Fin m) full full).1 h
  refine not_solved (Ξ := V p × V m) (fun b ξ => (ξ.1, cons b ξ.2)) (fun _ _ => rfl) (unif _) (fun b => ?_) lt
  have main := Indist.law_prod (Ξ := F2 → V m) (s := S) (ε := 1 / S)
    (X := fun q : (F2 → V m) × (V p × V m × (Fin m → F2 → V m)) => arrange b q.1
      (Sum.elim q.2.1 (Sum.elim (fun j => G (Sum.elim q.2.1 q.2.2.1) (none, j))
        fun c => plant₂ (fun i j => G (Sum.elim q.2.1 q.2.2.1) (some i, j)) q.2.2.1 q.2.2.2 c.1 c.2.1 c.2.2)))
    (Y := fun q : (F2 → V m) × (V p × V m × (Fin m → F2 → V m)) => arrange b q.1
      (Sum.elim q.2.1 (Sum.elim q.2.2.1 fun c => q.2.2.2 c.1 c.2.1 c.2.2))) fun u => by
      have := sec.map_proj (isProj_arrange b u)
      refine ((Indist.of_eq (law_congr fun ⟨w, x, z⟩ => ?_)).trans this).mono le_rfl (zero_add _).le
      refine congrArg (arrange b u) (congrArg (Sum.elim w) (congrArg (Sum.elim _) ?_))
      funext ⟨i, b', j⟩
      by_cases e : b' = x i
      · exact (congrFun (ite_eq_left e) j).trans (ite_eq_left e).symm
      · exact (congrFun (ite_eq_right e) j).trans (ite_eq_right e).symm
  refine Indist.mono ?_ hZ le_rfl
  convert main using 1
  · rw [← law_comp_snd fun _ => law_rows]
    rw [← law_equiv (⟨fun q : (F2 → V m) × (V p × V m × (Fin m → F2 → V m)) => ((q.2.1, q.2.2.1), (q.1, q.2.2.2)),
      fun q => (q.2.1, q.1.1, q.1.2, q.2.2), fun _ => rfl, fun _ => rfl⟩ : _ ≃ (V p × V m) × (F2 → V m) × (Fin m → F2 → V m))]
    refine law_congr fun q => Prod.ext rfl (funext fun v => ?_)
    refine Fin.cases ?_ (fun i => rfl) v
    funext b' j
    exact apply_ite (fun f : V m => f j) ..
  · symm
    have first : (law fun q : (F2 → V m) × V m => fun b' j => if b' = b then q.2 j else q.1 b' j) = unif _ := by
      have := law_comp (law_plant₂ (I := Unit) (P := V m) fun _ => b) fun U => U ()
      rw [law_apply] at this
      rw [← this, ← law_equiv (⟨fun q : (F2 → V m) × V m => (fun _ => q.1, fun _ => q.2), fun q => (q.1 (), q.2 ()),
        fun _ => rfl, fun _ => rfl⟩ : _ ≃ (Unit → F2 → V m) × (Unit → V m))]
      exact law_congr fun q => funext₂ fun b' j => (apply_ite (fun f : V m => f j) ..).symm
    have all : (law fun q : V p × ((F2 → V m) × V m) × (Fin m → F2 → V m) =>
        (q.1, rows (fun b' j => if b' = b then q.2.1.2 j else q.2.1.1 b' j, q.2.2))) = unif _ :=
      law_pair_unif (X := fun w => w) law_id fun _ =>
        (law_comp (law_pair_unif first fun _ => law_id (Ω := Fin m → F2 → V m)) rows).trans law_rows
    rw [← all, ← law_equiv (⟨fun q : (F2 → V m) × (V p × V m × (Fin m → F2 → V m)) => (q.2.1, (q.1, q.2.2.1), q.2.2.2),
      fun q => (q.2.1.1, q.1, q.2.1.2, q.2.2), fun _ => rfl, fun _ => rfl⟩ :
        _ ≃ V p × ((F2 → V m) × V m) × (Fin m → F2 → V m))]
    rfl

theorem kdm_not_solved (pos : 0 < m) (E : ThreeXors.Cipher m) {S Z : ℕ} {η : ℝ}
    (h : E.KDM S) (hZ : Z ≤ S) (lt : 1 / (S : ℝ) < η) : ¬Solved (labels (p := E.ctLen) E.dec) 0 Z η := by
  let msg (y : Fin (m + 1) → V m) : Option (Fin m) × Fin m → F2 := fun c => y (c.1.elim 0 Fin.succ) c.2
  let enc : V m → (Option (Fin m) × Fin m → F2) → V E.coins → V E.ctLen := E.enc
  have dec (x : V m) (r : V E.coins) (b y) : labels (p := E.ctLen) E.dec (enc x (msg y) r, cons b x) = y := by
    funext v j
    have := congrFun (E.correct x (msg y) r) (op v, j)
    refine Eq.trans this ?_
    refine Fin.cases rfl (fun _ => rfl) v
  refine not_solved (Ξ := (V m × V E.coins) × (Fin (m + 1) → V m))
    (fun b ξ => (enc ξ.1.1 (msg ξ.2) ξ.1.2, cons b ξ.1.1)) (fun _ _ => rfl)
    (law fun q : (Fin (m + 1) → F2 → V m) × (V m × V E.coins) => (enc q.2.1 (fun _ => 0) q.2.2, q.1)) (fun b => ?_) lt
  simp only [dec]
  have full := (ThreeXors.full_bits m).pairs (ThreeXors.full_bits E.coins)
  have main := Indist.law_prod (Ξ := Fin (m + 1) → F2 → V m) (s := S) (ε := 1 / S)
    (X := fun q : (Fin (m + 1) → F2 → V m) × (V m × V E.coins) =>
      ((enc q.2.1 (msg fun v => q.1 v (cons b q.2.1 v)) q.2.2 : V E.ctLen), q.1))
    (Y := fun q : (Fin (m + 1) → F2 → V m) × (V m × V E.coins) => ((enc q.2.1 (fun _ => 0) q.2.2 : V E.ctLen), q.1))
    fun U => by
      have sec := (ThreeXors.Split.ind_iff (Ω := V m × V E.coins) (Ω' := V m × V E.coins) (κ := Fin E.ctLen) full full).1
        (h (fun c => c.1.elim ⟨0, pos⟩ id) fun c t => c.1.elim (U 0 b c.2) fun i => U i.succ t c.2)
      have := sec.map_proj (f := fun c : V E.ctLen => (c, U)) (by fun_prop)
      refine ((Indist.of_eq (law_congr fun ⟨x, r⟩ => ?_)).trans this).mono le_rfl (zero_add _).le
      refine Prod.ext (congrArg (enc x · r) ?_) rfl
      funext ⟨o, j⟩
      cases o <;> rfl
  refine Indist.mono ?_ hZ le_rfl
  convert main using 1
  rw [← law_comp_fst (e := fun (ξ : V m × V E.coins) (q : (Fin (m + 1) → F2 → V m) × (Fin (m + 1) → V m)) =>
    plant₂ q.2 (cons b ξ.1) q.1) fun ξ => law_plant₂ _]
  rw [← law_equiv (⟨fun q : ((Fin (m + 1) → F2 → V m) × (Fin (m + 1) → V m)) × (V m × V E.coins) => ((q.2, q.1.2), q.1.1),
    fun q => ((q.2, q.1.2), q.1.1), fun _ => rfl, fun _ => rfl⟩ :
      _ ≃ ((V m × V E.coins) × (Fin (m + 1) → V m)) × (Fin (m + 1) → F2 → V m))]
  refine law_congr fun q => ?_
  have e : (fun v => plant₂ q.1.2 (cons b q.2.1) q.1.1 v (cons b q.2.1 v)) = q.1.2 := funext fun v => ite_eq_left rfl
  simp only [e]
  rfl

theorem sizes {g h : ℕ} {γ : ℝ} (hh : 0 < h) (one : h < g) (lt : γ < (g : ℝ) / h) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ m ^ c + c ≤ m ^ (c + 2) ∧ m + 1 ≤ m ^ (c + 2) ∧
      level γ m.log2 ≤ level ((g : ℝ) / h) m.log2 ∧
      1 / (level ((g : ℝ) / h) m.log2 : ℝ) < 1 / level γ m.log2 := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_log2.eventually (drop (ThreeXors.Split.one_lt hh one) lt 0)] with m two room
  have big := (room 0 (Nat.zero_le _)).1
  have c1 : c < m ^ c := Nat.lt_pow_self two
  have c2 : 1 ≤ m ^ c := by omega
  refine ⟨by omega, ?_, ?_, by omega, one_div_lt_one_div_of_lt (Nat.cast_pos.2 (level_pos ..)) (Nat.cast_lt.2 (by omega))⟩
  · rw [pow_add]; nlinarith [Nat.mul_le_mul two two]
  · rw [pow_add]; nlinarith [Nat.mul_le_mul_right m two]

theorem hardAt_of_hinting {g h : ℕ} {γ : ℝ} (hh : 0 < h) (one : h < g) (lt : γ < (g : ℝ) / h) :
    ThreeXors.HintingPRG g h → HardAt γ := by
  rintro ⟨p, G, c, N, size, sec⟩
  refine ⟨c + 2, ?_⟩
  filter_upwards [sizes hh one lt c, eventually_ge_atTop N] with m ⟨pos, a, b, le, lt⟩ hm
  exact ⟨p m, m + 1, labels (G m), 0, by omega, (size m).1.trans a, b,
    (hasCirc_labels (ThreeXors.Split.circ_iff.1 (size m).2)).mono a,
    hinting_not_solved (sec m hm _ (ThreeXors.Bridge.floor_pow _ g hh)) le lt⟩

theorem hardAt_of_kdm {g h : ℕ} {γ : ℝ} (hh : 0 < h) (one : h < g) (lt : γ < (g : ℝ) / h) :
    ThreeXors.ProjectionKDM g h → HardAt γ := by
  rintro ⟨E, c, N, size, sec⟩
  refine ⟨c + 2, ?_⟩
  filter_upwards [sizes hh one lt c, eventually_ge_atTop N] with m ⟨pos, a, b, le, lt⟩ hm
  exact ⟨(E m).ctLen, m + 1, labels (E m).dec, 0, by omega, (size m).1.trans a, b,
    (hasCirc_labels (ThreeXors.Split.circ_iff.1 (size m).2)).mono a,
    kdm_not_solved pos (E m) (sec m hm _ (ThreeXors.Bridge.floor_pow _ g hh)) le lt⟩

end Pke.WeakPrfs
