import NikeParties.Statements
import NikeParties.Basic.Efficient

/-!
# Black-box constructions

A black-box construction stays valid in the presence of any oracle, so a separating oracle rules it out. As a test of
the definition, we also show that a party can be removed.
-/

noncomputable section

namespace NikeParties

open Complexity

variable {k m : ℕ} {M : Model}

/-- Black-box constructions relativize. -/
theorem BlackBoxConstruction.relativizes [NeZero k] [NeZero m] (h : BlackBoxConstruction M k m) {O : Oracle}
    {P : ℕ → Protocol k Word} (plain : Plain P) (nike : IsNIKE O M P) : NIKEExists O M m := by
  obtain ⟨efficient, correct, secure⟩ := nike
  obtain ⟨P', efficient', correct', reduction⟩ := h O P efficient correct plain
  refine ⟨P', efficient', correct', fun D hD breaks => ?_⟩
  obtain ⟨S, hS, breaks⟩ := reduction O D hD breaks
  exact secure S (hS.of_oracle (.join .self .self)) breaks

theorem Separation.noBlackBoxConstruction (h : Separation) : NoBlackBoxConstruction := by
  intro M k _ construction
  obtain ⟨O, separates⟩ := h k
  obtain ⟨⟨P, plain, nike⟩, none⟩ := separates M
  exact none (construction.relativizes plain nike)

/-! ## A party can be removed -/

/-- The trusted party plays the last party too, and publishes that party's message in the reference string. -/
def Protocol.dropLast {K : Type} (P : Protocol (k + 1) K) : Protocol k K where
  setup := P.setup.bind fun crs => (P.gen (.last k) crs).map fun first => encode (crs, first.1)
  gen i crs := P.gen i.castSucc (decode (Word × Word) crs).1
  derive i state τ :=
    P.derive i.castSucc state ((decode (Word × Word) τ.1).1, Fin.snoc τ.2 (decode (Word × Word) τ.1).2)

/-- The same transcript, with the last message moved into the reference string. -/
def dropLastMessage (τ : Transcript (k + 1)) : Transcript k := (encode (τ.1, τ.2 (.last k)), fun i => τ.2 i.castSucc)

theorem Protocol.execution_dropLast {K : Type} (P : Protocol (k + 1) K) :
    P.dropLast.execution = P.execution.map fun run => (dropLastMessage run.1, fun i => run.2 i.castSucc) := by
  simp only [execution, dropLast, Law.bind_bind, Law.bind_map, Law.map_bind, Law.map_map, decode_encode, Law.pi_finSnoc]
  refine Law.bind_congr _ fun crs =>
    (Law.bind_comm ..).trans (Law.bind_congr _ fun first => Law.map_congr _ fun last => ?_)
  have messages :
      (fun i => (Fin.snoc (α := fun _ => Word × Word) first last i).1) = Fin.snoc (fun i => (first i).1) last.1 :=
    Fin.comp_snoc Prod.fst first last
  simp only [messages, dropLastMessage, Fin.snoc_castSucc, Fin.snoc_last]

theorem blackBoxConstruction_dropLast (M : Model) (k : ℕ) [NeZero k] : BlackBoxConstruction M (k + 1) k := by
  intro F P efficient ⟨length, rare⟩ _
  refine ⟨fun n => (P n).dropLast, ⟨?_, fun i => ?_, fun i => ?_⟩, ⟨fun _ _ _ _ => length .., ?_⟩,
    fun A D hD breaks => ?_⟩
  · exact efficient.setup.bind
      (((efficient.gen (.last k)).pull fun _ (p : Unit × Word) => p.2).map fun _ p first => encode (p.2, first.1))
  · exact (efficient.gen i.castSucc).pull fun _ crs => (decode (Word × Word) crs).1
  · exact (efficient.derive i.castSucc).pull fun _ (p : Word × Transcript k) =>
      (p.1, (decode (Word × Word) p.2.1).1, Fin.snoc p.2.2 (decode (Word × Word) p.2.1).2)
  · refine rare.of_le (.of_forall fun n => (abs_of_nonneg (Law.pr_nonneg ..)).trans_le ?_)
    simp only [Protocol.error, Protocol.execution_dropLast]
    exact (P n).execution.pr_mono fun _ ⟨i, j, ne⟩ => ⟨_, _, ne⟩
  · refine ⟨fun n p => D n (dropLastMessage p.1, p.2),
      (hD.of_oracle .right).pull fun _ (p : Transcript (k + 1) × Word) => (dropLastMessage p.1, p.2), ?_⟩
    simp only [Breaks, Protocol.advantage, Protocol.execution_dropLast] at breaks
    exact breaks

end NikeParties
