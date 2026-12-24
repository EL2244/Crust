import Join.RoundErrors
import Join.DigestFormat
/-! Instances at real sizes: the node system N0 with its OK proof (N0ok), the carrier car, and the row ρ0. The node's tables are a simple instance: one gate weight says whether all records of the content satisfy P, meant as having bodies that pass Check (eqs; not efficient). -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2000
namespace LoggedLedger
namespace KitInstances
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs
abbrev F := ZMod 2
abbrev B := ClaimLayer.Bf 16
abbrev K := ClaimLayer.Kf 16 8
abbrev K' := ClaimLayer.Kf 16 4
theorem cB : Fintype.card B = 2 ^ 16 := cardB (by norm_num)
theorem cK : Fintype.card K = 2 ^ 128 := cardK 8 (by norm_num)
noncomputable def em (α β : Type) [Inhabited β] : α → β := if h : Nonempty (α ↪ β) then h.some else default
theorem em_inj {α β : Type} [Inhabited β] [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) :
    Function.Injective (em α β) := by
  rw [em, dif_pos (Function.Embedding.nonempty_of_card_le h)]; exact Function.Embedding.injective _
noncomputable instance : Inhabited B := ⟨0⟩
noncomputable instance : Inhabited K := ⟨0⟩
noncomputable def βB := finBasisOfFinrankEq F B (GaloisField.finrank 2 (by norm_num))
noncomputable def κ := finBasisOfFinrankEq B K (FiniteField.finrank_extension B 2 8)
noncomputable def pN : Fin 23 × Fin 2849 ↪ B := ⟨_, em_inj (by simp [cB])⟩
theorem exβ : ∃ g : Fin 16 → B, ∀ j j', Algebra.trace F B (g j * βB j') = @ite _ (j' = j) (propDecidable _) 1 0 :=
  ⟨_, NodeRounds.dual_exists βB⟩
theorem exD : ∃ (D : Finset B) (S : Fin 23 → Finset D), (∀ q, 2849 ≤ #(S q)) ∧ ∀ q q', q ≠ q' → Disjoint (S q) (S q') :=
  ⟨univ, fun q => univ.map ⟨fun j => ⟨pN (q, j), mem_univ _⟩, fun _ _ e => (Prod.mk.inj (pN.injective (Subtype.mk.inj e))).2⟩,
    fun _ => by rw [card_map, card_univ, Fintype.card_fin], fun q q' ne => disjoint_left.mpr fun _ a b => by
    obtain ⟨_, -, rfl⟩ := mem_map.mp a
    obtain ⟨_, -, e⟩ := mem_map.mp b
    exact ne (Prod.mk.inj (pN.injective (Subtype.mk.inj e))).1.symm⟩
noncomputable def N0 : NodeRounds.Sys F B K (Fin 16) (Unit × Unit) (Fin (63 + 1)) (Fin 130) (Fin (402 + 1)) Unit Unit (Fin 23) where
  k := 1640
  m := 1
  d := 4
  r := 194
  Θ := 2221
  cb := 1
  w := 127
  β := βB
  βs := exβ.choose
  tr := Algebra.trace F B
  gate _ := 1
  p1 := em _ _
  p2 := em _ _
  co := 0
  U := 0
  pk := 0
  mon := 0
  Dom := exD.choose
  Th := {θ | (minpoly F θ).natDegree = finrank F K}
  bin := ClaimLayer.rep F
  St := exD.choose_spec.choose
theorem th : 2 ^ 128 ≤ #N0.Th + 2 ^ 64 := by
  have := theta_ge (b := 16) (g := 8) (a := 6) (by norm_num) (by norm_num)
  rw [Fintype.card_subtype] at this
  exact this
theorem N0ok : N0.OK where
  dual := exβ.choose_spec
  k1 := by decide
  d1 := by decide
  deg _ := by simp [N0]
  i1 := em_inj (by simp [cK])
  i2 := em_inj (by simp [cK])
  two := by simp
  mon_inj _ _ _ := rfl
  mon_deg _ := by simp [N0]
  Th_ne := card_pos.mp (by have := th; omega)
  bin θ h γ := by
    refine ⟨?_, rep_val ⟨θ, (mem_filter.mp h).2⟩ γ⟩
    have r : finrank F K = 128 := rank_of_card (by rw [cK, ZMod.card])
    rcases rep_deg (F := F) θ γ with d | d
    · rw [r] at d
      exact ((ClaimLayer.deg_lt_iff _ _).mp d).elim (fun e => (congrArg natDegree e).trans_le (Nat.zero_le _)) Nat.le_of_lt_succ
    · exact (congrArg natDegree d).trans_le (Nat.zero_le _)
  disj := exD.choose_spec.choose_spec.2
  Θ := by decide
abbrev W := Option (Fin 256) × Fin 8
abbrev ChL := ClaimLayer.Coin1 K Unit 640 × (Unit → K) × {r : K // r ∉ ({0} : Finset K)} × ClaimLayer.Coin6 F B K (∅ : Finset W) 640 ×
  ClaimLayer.Coin7 (Fin 64) (Fin 1024) 40
abbrev ChN := (Fin (N0.r + 1) → (Unit → K') × (Unit → K')) × ((Unit → K) × (Fin (63 + 1) → K) × (Fin (402 + 1) → K)) × (K × K) ×
  (N0.Th × K × K) × ∀ q, N0.St q
theorem neCh : Nonempty (ChL × ChN) := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 64))) (n := 40) (by simp)
  obtain ⟨θ, h⟩ := N0ok.Th_ne
  exact ⟨(0, 0, ⟨1, by simp⟩, ((⟨θ, (mem_filter.mp h).2⟩, 0, 0), 0), ⟨T, hT⟩, 0), 0, 0, 0, (⟨θ, h⟩, 0),
    fun q => ⟨_, (card_pos.mp (lt_of_lt_of_le (by norm_num) (exD.choose_spec.choose_spec.1 q))).choose_spec⟩⟩
def Ch := ChL × ChN
noncomputable instance : Fintype Ch := @Fintype.ofFinite _ (inferInstanceAs (Finite (ChL × ChN)))
noncomputable instance : Inhabited Ch := ⟨neCh.some⟩
abbrev Lk := Fin 256 → Bool
abbrev Hs := Fin 512 → Bool
abbrev Tx := (Fin 2 → K[X]) × (Fin 2 → K[X]) × B[X] × K'[X] × (Fin 1 → Fin 1640 → K)
abbrev Pl := ℕ × List (Hs × Unit)
abbrev St := (Unit × (W → B)) ⊕ (Hs × Hs) ⊕ Tx ⊕ (ℕ → Hs)
/-- A header holds a statement, and for each slot a name, a weight less 1 and the child's type. -/
noncomputable abbrev car : Car where
  Ty := Bool
  Hd := K × (Fin 2 → Lk × ℕ × Bool)
  Sl := Fin 2
  Port := Option (Fin 2)
  Msg := Tx × Pl
  Cl := Fin 2 → K
  Sym := W → B
  Salt := Unit
  Chal := Ch
  NV := K
  Wit := F
  Str := St
  Hash := Hs
  Root := (ℕ → Hs) × Pl
  Dig := Hs × ℕ × ℕ
  Link := Lk
  K := K
  Word := Fin (63 + 1) × Fin (402 + 1) → K
  finWord := Fintype.ofFinite _
noncomputable def lay : ClaimLayer.Layout F B (Fin 16 × Fin 4) 4 1624 :=
  (ClaimLayer.layout_exists (k₀ := 1624) βB (X ^ 4) (monic_X_pow _) (natDegree_X_pow _) (by norm_num)).choose
noncomputable abbrev node (P : car.Rec → Prop) : Node car F B K' 63 402 where
  J := Fin 16
  I1 := Unit
  I2 := Unit
  A2 := Fin 130
  E := Unit
  σ := Unit
  Q := Fin 23
  N0 := N0
  co := 0
  U := 0
  pk := 0
  sl _ := (0 : Fin 1)
  ix a := Fintype.equivFin _ a
  col s _ := s (none, 0)
  c1 ρ := ρ.2.1
  c2 ρ := ρ.2.2.1
  c3 ρ := ρ.2.2.2.1
  c4 ρ := ρ.2.2.2.1.1
  c5 ρ := ρ.2.2.2.2.1
  c6 ρ := ρ.2.2.2.2.2
  m2 m := m.1.2.2.2.1
  mP m := m.1.1
  mP' m := m.1.2.1
  m4 m := m.1.1
  mJ m := m.1.1
  mv m := m.1.2.2.2.2
  m6 m := m.1.2.2.1
  Γ _ _ L _ a b _ := if ∀ r ∈ L, P r then 0 else if b = 0 then if a = 0 then 1 else 0 else 0
  y := 0
def cut (id : Bool) (x : Hs) : Hs := fun i => (i.1 < 480 || !id) && x i
abbrev ρ0 : ClaimLayer.Row := ⟨4, 1624, 256, 40, 9493, 2393, 640, 262144, 119500, 116000, 111500, 65536, 19⟩
theorem eqs {P hd c L q w} : ((node P).N hd).Eqs w ((node P).sl c) ((node P).Γ hd c L) ((node P).y hd c q) ↔ ∀ r ∈ L, P r := by
  have : ∀ (G : Fin 1 → K) v, ((node P).N hd).form G 0 v = ∑ j, G j := fun G v => by
    show ∑ j : Fin 1, G j * MvPolynomial.eval v 1 + ∑ n : Fin 1640, (0 : K) * v n = _
    simp
  have e : ∀ e a b v, ((node P).N hd).form ((node P).Γ hd c L e a b) (((node P).N hd).U ((node P).sl c) e a b) v =
      if ∀ r ∈ L, P r then 0 else if b = 0 then if a = 0 then 1 else 0 else 0 := fun _ _ _ _ => (this _ _).trans (Fin.sum_univ_one _)
  simp only [NodeRounds.Sys.Eqs, e]
  by_cases e : ∀ r ∈ L, P r
  exacts [by simpa [if_pos e] using e, by simp [e]]
end KitInstances
end LoggedLedger
