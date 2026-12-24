import BlockCiphers.LargeSBoxes.Equations.Assumption
import BlockCiphers.SecretSBoxes.KeyFromCodebook.Notions

/-! The two assumptions, restated for the circuits and probabilities that the proofs use. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke ThreeXors.Bridge ThreeXors.Split Classical
open LargeSBoxes (io_lt)

theorem in_full (a n u M : ℕ) : ThreeXors.Full (ThreeXors.tuples (blocks a n u) M) := (((ThreeXors.full_bits u).tuples n).tuples a).tuples M

theorem codebookAssumptionStep : CodebookAssumptionStep := fun a n a' n' C ρ L ⟨N, H⟩ => ⟨N, fun u hu j hj A hA => by
  have H := H u hu j hj
  generalize 2 ^ (ρ * u) = M at *
  let uu (z : Fin M × (Position a n u ⊕ Position a' n' u) ⊕ Position a n u → F2) : (Fin M → Bk a n u × Bk a' n' u) × Bk a n u :=
    (fun m => (fun r i t => z (.inl (m, .inl (r, i, t))), fun r i t => z (.inl (m, .inr (r, i, t)))), fun r i t => z (.inr (r, i, t)))
  have hun : IsProj uu := by unfold uu; fun_prop
  have pj : IsProj fun (x : Bk a' n' u) (q : Position a' n' u) => x q.1 q.2.1 q.2.2 := by fun_prop
  obtain ⟨E, p, w⟩ := H (fun z q => A (uu z) q.1 q.2.1 q.2.2) ((circ_iff (κ := Position a' n' u)).2 (pj.comp_circ (hA.comp_proj hun)))
  refine ⟨⟨E, p⟩, lt_of_le_of_lt (Law.pr_mono _ fun x h y => funext fun q => ?_) (io_lt (Ω := Fin M → Bk a n u) (in_full a n u M) _ w)⟩
  exact congrArg (fun b : Bk a' n' u => b q.1 q.2.1 q.2.2) (h y)⟩

def KeyHardAt {r s a n u : ℕ} (C : (KK r s n u → Bk a n u → Bk a n u) → Prop) (M t : ℕ) : Prop := ∃ enc, C enc ∧
  HardToFind (fun (S : {S : KK r s n u // KP S}) (x : Bk a n u) => (x, enc S.1 x)) (fun S (T : KK r s n u) => KP T ∧ enc T = enc S.1) M t (1 / 2)

theorem keyAssumptionStep {r s a n : ℕ} (C : (u : ℕ) → (Key r s n u → Block a n u → Block a n u) → Prop) (ρ : ℕ) (L : ℕ → ℕ → Prop) :
    KeyRecoveryIsHard C ρ L → AtAllLengths (fun u => KeyHardAt (C u)) ρ L := fun ⟨N, H⟩ => ⟨N, fun u hu j hj => by
  obtain ⟨enc, he, H⟩ := H u hu j hj
  refine ⟨enc, he, fun A hA => ?_⟩
  generalize 2 ^ (ρ * u) = M at *
  let uu (z : Fin M × (Position a n u ⊕ Position a n u) → F2) : Fin M → Bk a n u × Bk a n u :=
    fun m => (fun r i t => z (m, .inl (r, i, t)), fun r i t => z (m, .inr (r, i, t)))
  have hun : IsProj uu := by unfold uu; fun_prop
  have pj : IsProj fun (x : KK r s n u) (q : Fin r × Fin s × Fin n × V u × Fin u) => x q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by fun_prop
  obtain ⟨S, p, w⟩ := H (fun z q => A (uu z) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    ((circ_iff (κ := Fin r × Fin s × Fin n × V u × Fin u)).2 (pj.comp_circ (hA.comp_proj hun)))
  exact ⟨⟨S, fun r s i a b e => p r s i a b e⟩, lt_of_le_of_lt (Law.pr_mono _ fun x h => ⟨fun r s i a b e => h.1 r s i e, h.2⟩)
    (io_lt (Ω := Fin M → Bk a n u) (in_full a n u M) _ w)⟩⟩

theorem in_gfn {n u M t : ℕ} : KeyHardAt (FourBranchDesign n u) M t → FourBranchKeyHardAt n u M t := fun ⟨_, ⟨L, h, rfl⟩, f⟩ => ⟨L, h, f⟩

theorem fourBranchAssumption {K ρ : ℕ} (L : ℕ → ℕ → Prop) (T : KeyRecoveryIsHard (FourBranchDesign K) ρ L) :
    AtAllLengths (FourBranchKeyHardAt K) ρ L := (keyAssumptionStep _ ρ L T).imp fun _ h u hu j hj => in_gfn (h u hu j hj)

theorem in_ded {r s a n u M t j e : ℕ} {C : (KK r s n u → Bk a n u → Bk a n u) → Prop} {D : (Bk a n u → Bk a n u) → Prop}
    (k : ∀ enc, C enc → KeyFromCodebook enc (2 ^ e) ∧ ∀ S, KP S → D (enc S)) (le : j + e + a * (n * u) + 1 ≤ t) (h : KeyHardAt C M (2 ^ t)) : CodebookHardAt D M (2 ^ j) := fun A hA => by
  obtain ⟨enc, he, f⟩ := h
  obtain ⟨⟨B, hB, b⟩, d⟩ := k enc he
  have all := HasCirc.pi_const (δ := fun _ : Bk a n u => Bk a n u) (f := fun (x : Fin M → Bk a n u × Bk a n u) y => A (x, y)) fun y =>
    hA.comp_proj (IsProj.prodMk IsProj.id (IsProj.const y))
  have cd : Fintype.card (Bk a n u) = 2 ^ (a * (n * u)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]; rw [mul_comm, mul_comm u]
  rw [cd, ← pow_add] at all
  obtain ⟨S, w⟩ := f _ ((hB.comp all).mono (by
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have := Nat.pow_le_pow_right two_pos (show e ≤ t by omega)
    have := Nat.pow_le_pow_right two_pos (show a * (n * u) + j ≤ t by omega)
    rw [pow_succ]; omega))
  refine ⟨⟨enc S.1, d S.1 S.2⟩, lt_of_le_of_lt (Law.pr_mono _ fun x h => ?_) w⟩
  have e : (fun y => A (fun i => (x i, enc S.1 (x i)), y)) = enc S.1 := funext h
  show KP (B fun y => A (fun i => (x i, enc S.1 (x i)), y)) ∧ enc (B fun y => A (fun i => (x i, enc S.1 (x i)), y)) = enc S.1
  rw [e]
  exact b S.1 S.2

end BlockCiphers.SecretSBoxes
