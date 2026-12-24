import EvaluationWithoutOT.OneOracle.Fixing.Findings
import Shared.LinearAlgebra.Growth

/-! # A finding fits into polynomially many bits of advice -/

noncomputable section
namespace EvaluationWithoutOT
open Classical Shared

variable {Addr Req Ans : Type} {S : ℕ → Service Addr Req Ans}

/-- Keys, addresses and values have at most `b` bits, and a request reads at most `b` cells. -/
structure Service.SizeAtMost (S : Service Addr Req Ans) (b : ℕ) : Prop where
  keys : S.keys ≤ 2 ^ b
  cells : S.cells.card ≤ 2 ^ b
  values : ∀ a ∈ S.cells, ∀ v ∈ (S.cellLaw a).support, v ≤ 2 ^ b
  reads : ∀ r, ∃ F : Finset Addr, F.card ≤ b ∧ ∀ J, DependsOn (S.serve J r) F

/-- One polynomial bound serves for all the security parameters up to `s`. -/
theorem PolySize.exists_bound (size : PolySize S) : ∃ b, PolyBounded b ∧ ∀ s, ∀ κ ≤ s, (S κ).SizeAtMost (b s) := by
  obtain ⟨b₀, poly₀, size⟩ := size
  obtain ⟨b, poly, mono, above⟩ := poly₀.exists_monotone
  refine ⟨b, poly, fun s κ le => ?_⟩
  obtain ⟨keys, cells, values, reads⟩ := size κ
  have bits : b₀ κ ≤ b s := (above κ).trans (mono le)
  have power := Nat.pow_le_pow_right Nat.two_pos bits
  exact ⟨keys.trans power, cells.trans power, fun a ha v hv => (values a ha v hv).trans power,
    fun r => (reads r).imp fun _ => .imp_left (·.trans bits)⟩

variable (S) in
/-- Seven numbers describe a finding: the security parameter, two public keys, two secret keys, the number of a cell and
its value. -/
def Finding.ofNumbers (x : Fin 7 → ℕ) : Finding Addr :=
  ⟨⟨x 0, fun j => cond j (x 1) (x 2)⟩, fun j => cond j (x 3) (x 4), (S (x 0)).cells.toList[x 5]?.map (·, x 6)⟩

/-- None of them is longer than a public key can be. -/
theorem Finding.Small.exists_numbers {f : Finding Addr} {s b : ℕ} (small : f.Small S s)
    (size : ∀ κ ≤ s, (S κ).SizeAtMost b) :
    ∃ x : Fin 7 → ℕ, (∀ i, x i < 2 ^ ((b + 1) * 4 + (s + 4))) ∧ Finding.ofNumbers S x = f := by
  obtain ⟨⟨κ, pk⟩, sk, cell⟩ := f
  obtain ⟨le, range, keys, random⟩ := small
  dsimp only at le range keys random
  have size := size κ le
  have fits {v : ℕ} (h : v ≤ 2 ^ b) : v < 2 ^ ((b + 1) * 4 + (s + 4)) :=
    h.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have pkFits (j) : pk j < 2 ^ ((b + 1) * 4 + (s + 4)) := by
    refine (range j).trans_le ?_
    rw [pow_add, pow_mul, Service.publicKeys]
    gcongr <;> grind [size.keys]
  have κFits : κ < 2 ^ ((b + 1) * 4 + (s + 4)) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨i, v, hi, hv, e⟩ : ∃ i v, i ≤ 2 ^ b ∧ v ≤ 2 ^ b ∧ (S κ).cells.toList[i]?.map (·, v) = cell := by
    rcases cell with _ | ⟨a, v⟩
    · exact ⟨(S κ).cells.card, 0, size.cells, Nat.zero_le _, by simp⟩
    · obtain ⟨ha, hv⟩ := random a v rfl
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 ha)
      exact ⟨i, v, le_trans (by simpa using hi.le) size.cells, hv.elim (· ▸ Nat.zero_le _) (size.values a ha v),
        by rw [List.getElem?_eq_getElem hi, e]; rfl⟩
  refine ⟨![κ, pk true, pk false, sk true, sk false, i, v], ?_, by simp [Finding.ofNumbers, funext_iff, e]⟩
  simp [Fin.forall_fin_succ, κFits, pkFits, fun j => fits ((keys j).trans size.keys), fits hi, fits hv]

/-- So there are only `2 ^ poly(s)` findings up to the security parameter `s`. -/
theorem PolySize.few_findings (size : PolySize S) :
    ∃ b, PolyBounded b ∧ ∀ s, ∃ U : Finset (Finding Addr), U.card ≤ 2 ^ b s ∧ ∀ f, f.Small S s → f ∈ U := by
  obtain ⟨b, poly, size⟩ := size.exists_bound
  refine ⟨fun s => ((b s + 1) * 4 + (s + 4)) * 7, by fun_prop, fun s =>
    ⟨(Fintype.piFinset fun _ => Finset.range (2 ^ ((b s + 1) * 4 + (s + 4)))).image (Finding.ofNumbers S),
      Finset.card_image_le.trans (by simp [pow_mul]), fun f small => ?_⟩⟩
  obtain ⟨x, short, rfl⟩ := small.exists_numbers (size s)
  exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (short i))

end EvaluationWithoutOT
