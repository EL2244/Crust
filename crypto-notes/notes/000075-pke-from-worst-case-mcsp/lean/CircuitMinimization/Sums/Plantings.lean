import CircuitMinimization.Sums.Garbling
import CircuitMinimization.Sums.Plantings.Composition
import CircuitMinimization.Sums.Plantings.OneSum

/-! # Building plantings

A planting behaves like a circuit with oracle gates. A local sum and a lock plant the sum of many values with few queries, and plantings
can be substituted into each other. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

def Planting.mono {C : Cipher} {G Z : Str} {O : G → F2} {f : Z → F2} {cost q cost' q' : ℕ} (P : Planting C O f cost q)
    (h : cost ≤ cost') (hq : q ≤ q') : Planting C O f cost' q' :=
  { P with
    small := ⟨P.small.short.trans h, P.small.few_bits.trans h, P.small.few_queries.trans hq, P.small.circuit.mono h⟩
    prepared := fun Y => let ⟨Ω, enc, affine, near⟩ := P.prepared Y; ⟨Ω, enc, affine, fun z => (near z).mono h⟩ }

/-- **A local sum and a lock plant a sum.** The decoder opens one lock for each table. -/
theorem plant_local_sum : ∃ c, ∀ {C : Cipher} {G Z : Str} {D : Type} [Fintype D] {O : G → F2} {β : Z → D → F2}
    {cost tables a w cost' q y : ℕ} (S : LocalSum C D cost tables a w), Lock C O β (.of (Idx S.Word → C.Key)) cost' q →
    cost ≤ y → tables ≤ y → 2 ^ a ≤ y → w ≤ y → cost' ≤ y → C.t ≤ y →
    Nonempty (Planting C O (fun z => ∑ j, β z j) (y ^ c) (tables * q)) := by
  classical
  obtain ⟨c, garbling⟩ := garbling
  refine ⟨4 * c + 4, fun {C G Z D _ O β cost tables a w cost' q y} S L cost_le tables_le addresses words cost'_le t_le => ?_⟩
  let _ : Fintype S.Address := Fintype.ofFinite _
  have lam_le := C.lam_le.trans t_le
  have big : 24 ≤ y := C.long_keys.trans lam_le
  have bits := S.few_bits.trans cost_le
  have few := S.few_tables.trans tables_le
  have text := L.small.short.trans cost'_le
  have short : len S.Address ≤ y := S.short_addresses.trans (Nat.lt_two_pow_self.le.trans addresses)
  have count : Fintype.card S.Address ≤ y :=
    card_le_two_pow_len.trans ((Nat.pow_le_pow_right two_pos S.short_addresses).trans addresses)
  have indicators := (HasCirc.pi_const fun i : S.Q × S.Address =>
    (hasCirc_eq_const i.2).comp_proj (IsProj.apply (δ := fun _ => S.Address) i.1)).comp S.address_circuit
  have circuit : HasCirc (OneSum.features S) (y ^ 4) :=
    (indicators.share (g := fun s => Sum.elim s.1 s.2) (IsProj.hasCirc (s := 0) (by fun_prop))).mono
      (by rw [Fintype.card_prod]; monomial_bound big)
  obtain ⟨Γ⟩ := garbling C (OneSum.features S) (OneSum.Message S L) circuit (by monomial_bound big)
    (by rw [Fintype.card_sum, Fintype.card_prod]; monomial_bound big)
    (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; monomial_bound big) (by monomial_bound big)
  refine (OneSum.nonempty_planting S L Γ).map (·.mono ?_ le_rfl)
  have pos : 0 < (y ^ 4) ^ c := by positivity
  rw [add_comm (4 * c), pow_add, pow_mul]
  generalize (y ^ 4) ^ c = N at pos
  monomial_bound big

/-- **Plantings compose.** The numbers of queries multiply. The cost grows by a polynomial in y, however large it was before. -/
theorem plant_comp : ∃ c, ∀ {C : Cipher} {G G' Z : Str} {O : G → F2} {O' : G' → F2} {f : Z → F2} {cost q q' y : ℕ},
    Planting C O f cost q → Planting C O' O y q' → q ≤ y → len G ≤ y → C.t ≤ y →
    Nonempty (Planting C O' f (cost + y ^ c) (q * q')) := by
  obtain ⟨c, garbling⟩ := garbling
  refine ⟨4 + 4 * c, fun {C G G' Z O O' f cost q q' y} P R queries short t_le => ?_⟩
  have lam_le := C.lam_le.trans t_le
  have big : 24 ≤ y := C.long_keys.trans lam_le
  have few := P.small.few_queries.trans queries
  have text := R.small.short
  obtain ⟨Γ⟩ := garbling C (fun (x : Composition.PointBit P → F2) (i : Option _) => i.elim 1 x) (Composition.Message P R)
    (y := y ^ 4) (IsProj.hasCirc (.pi fun i => .elim i (.const 1) .id))
    (by rw [Fintype.card_prod, card_idx]; monomial_bound big)
    (by rw [Fintype.card_option, Fintype.card_prod, card_idx]; monomial_bound big)
    (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin, Fintype.card_prod, card_idx]; monomial_bound big)
    (by monomial_bound big)
  refine ⟨(P.comp R Γ).mono ?_ le_rfl⟩
  have pos : 0 < (y ^ 4) ^ c := by positivity
  rw [add_assoc, pow_add y, pow_mul]
  refine Nat.add_le_add_left ?_ _
  generalize (y ^ 4) ^ c = N at pos
  monomial_bound big

end CircuitMinimization.Sums
