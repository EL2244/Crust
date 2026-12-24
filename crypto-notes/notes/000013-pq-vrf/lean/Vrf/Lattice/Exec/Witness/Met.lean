import Vrf.Lattice.Exec.Main
/-! # Stored keys exist, and the premises on the executable forms hold together -/
namespace Vrf.Lattice.Exec
open Common

/-- Each table is served by a hash that returns the bytes asked. -/
def Served : Prop := ∀ (P : Params) (g : Bytes → P.Stream), ∃ H, Serves P H g ∧ ∀ x n, (H x n).size = n
/-- On some table all five streams last, each seed gives a stored key that holds the model's key, and the other three algorithms return.
The proof takes the table of zeros. -/
def MetAt (P : Params) (T : Lits) : Prop := ∃ H g, Serves P H g ∧ (∀ x n, (H x n).size = n) ∧ T.Ok P ∧ (∀ head, Matrices P g head) ∧
  (∀ pk x proof, ∃ o, verify P H P.tables pk x proof = some o) ∧ ∀ seed, ∃ (k : Key P) (k' : SecretKey P),
    expandSeed P H seed = some k ∧ fixed g (Lattice.expandSeed P seed) = .pure k' ∧ k.Holds k' ∧
    Lasts (g (xofIn P 1 (List.ofFn seed))) P.afterWeight 255 (Streams.ternaries P) ∧
    (∀ x, ∃ o, evaluate H k x = some o) ∧ ∀ x rnd, ∃ r, prove H T (rule P) k x rnd = some r
def Met : Prop := (∀ P, Nonempty (Key P)) ∧ Served ∧ MetAt cat1 lits1 ∧ MetAt cat3 lits3 ∧ MetAt cat5 lits5 ∧ MetAt tight litsTight

theorem served : Served := fun P g =>
  ⟨fun x n => ⟨.ofFn fun i : Fin n => if h : i.val < P.stream then .ofFin (g x ⟨i, h⟩) else 0⟩, fun x n i h => (congrArg UInt8.toFin (Array.getElem_ofFn _)).trans (by simp), fun _ _ => Array.size_ofFn⟩
theorem metAt {P T} (hP : P ∈ [cat1, cat3, cat5, tight]) (hT : T.Ok P) : MetAt P T := by
  obtain ⟨H, g, s, n, l, a, b, c, d⟩ := answers P hP
  simp only [Streams.uses, List.forall_mem_cons] at l
  obtain ⟨-, -, l3, l6, l7, -, lt, -⟩ := l
  refine ⟨H, g, s, n, hT, fun _ => ⟨fun _ _ => l3 _, l6 _, l7 _⟩, fun _ _ _ => Option.isSome_iff_exists.1 (c ..), fun seed => ?_⟩
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (a seed)
  obtain ⟨k', e', h⟩ := keygen_computes P H g s seed k e
  exact ⟨k, k', e, e', h, lt _, fun _ => Option.isSome_iff_exists.1 (b ..), fun _ _ => Option.isSome_iff_exists.1 (d ..)⟩
theorem met : Met := let ⟨a, b, c, d⟩ := tables_are_listed
  ⟨fun P => let S := secretsOf P 1 1; ⟨⟨⟨.make ⟨0, 0, 0, 0, 0, 0⟩ S, layer P P.q 0 0 S.e7 S.k, []⟩, 0, S⟩⟩, served, metAt (by simp) a, metAt (by simp) b, metAt (by simp) c, metAt (by simp) d⟩
instance (P : Params) : Nonempty (Key P) := met.1 P
end Vrf.Lattice.Exec
