import Vrf.Lattice.Exec.Main
import Vrf.Lattice.Exec.Hash
/-! # Both directions at once, on the hash that SPEC.md names for each set -/
namespace Vrf.Lattice.Exec
open Common Fips204.Keccak

/-- The hash of a set, by its category. -/
def hashOf (P : Params) : Bytes → ℕ → Fin 256 := if P.cat = 1 then shake128 else shake256
/-- The premise of `Returns` reads the five streams that it names and no others. -/
def MatricesMet : Prop := ∀ (P : Params) (g : Bytes → P.Stream) head, let L (x n) := Lasts (g x) 0 P.q n
  Matrices P g head ↔ L (xofIn P 0 [3]) (1024 * P.n2 ^ 2) ∧ L (xofIn P 0 [4]) (1024 * P.n2 ^ 2) ∧ L (xofIn P 0 [5]) (1024 * P.n2 ^ 2) ∧
    L (xofIn P 0 [6]) (256 * (P.r6 * P.n6) * P.n2) ∧ L (xofIn P 2 head) (256 * P.bind * P.n6)
/-- The streams that `Returns` asks to last do so but for 2^-200 each. -/
def LastsWhereAsked : Prop := ∀ P ∈ [cat1, cat3, cat5, tight],
  let F (start M n) := (unif P.Stream).toOuterMeasure {s | ¬ Lasts s start M n} ≤ 2⁻¹ ^ 200
  F 0 P.q (256 * P.n2 * P.n2 * 4) ∧ F 0 P.q (256 * P.n2 * P.n6 * P.r6) ∧ F 0 P.q (256 * P.n6 * P.bind * 1) ∧
    F P.afterWeight 255 (Streams.ternaries P)
/-- On SHAKE, the executable Verify accepts or refuses exactly as the model does, and Evaluate and Prove return what the model returns. -/
def TotalAt (P : Params) (T : Lits) : Prop := let H := shakeAt P; let g : Bytes → P.Stream := fun x i => hashOf P x i
  (∀ pk x proof, Matrices P g (pk.take (P.offset 6)) →
    ∃ o, verify P H T.F pk x proof = some o ∧ fixed g (Lattice.verify P pk x proof) = .pure (o.map Vector.get)) ∧
  ∀ seed k, expandSeed P H seed = some k → ∃ k', fixed g (Lattice.expandSeed P seed) = .pure k' ∧ k'.pk = k.pk ∧ ∀ x,
    (∃ o, evaluate H k x = some o ∧ fixed g (Lattice.evaluate P k' x) = .pure o.get) ∧
    ∀ rnd, ∃ r, prove H T (rule P) k x rnd = some r ∧ fixed g (Lattice.prove (rule P) k' x rnd) = .pure (r.1, k'.repeats, r.2)
def Total : Prop := TotalAt cat1 lits1 ∧ TotalAt cat3 lits3 ∧ TotalAt cat5 lits5 ∧ TotalAt tight litsTight

theorem matricesMet : MatricesMet := fun P g head => by
  simp only [Matrices, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]
  rw [show 256 * P.n2 * P.n2 * 4 = 1024 * P.n2 ^ 2 by ring, show 256 * P.n2 * P.n6 * P.r6 = 256 * (P.r6 * P.n6) * P.n2 by ring,
    show 256 * P.n6 * P.bind * 1 = 256 * P.bind * P.n6 by ring]
theorem lastsWhereAsked : LastsWhereAsked := fun P h => by
  have l := streams_last P h
  simp only [Streams.uses, List.forall_mem_cons] at l
  exact ⟨l.2.2.1, l.2.2.2.1, l.2.2.2.2.1, l.2.2.2.2.2.2.1⟩
theorem total : Total := by
  have one {P H shake T} (hP : P ∈ [cat1, cat3, cat5, tight]) (s : Serves P H (fun x i => shake x i) ∧ ∀ x n, (H x n).size = n)
      (R : Runs P H shake T) (e : shakeAt P = H) (e' : hashOf P = shake) : TotalAt P T := by
    subst e'
    rw [TotalAt, e]
    obtain ⟨-, b, c, d⟩ := all_return P hP _ _ s.1 s.2
    refine ⟨fun pk x π m => ?_, fun seed k e => ?_⟩
    · obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (c T.F pk x π m); exact ⟨o, e, R.2.1 _ _ _ _ e⟩
    obtain ⟨k', e', p, ev, pr⟩ := R.2.2 seed k e
    refine ⟨k', e', p, fun x => ⟨?_, fun rnd => ?_⟩⟩
    · obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (b k x); exact ⟨o, e, ev _ _ e⟩
    · obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (d T (rule P) k x rnd); exact ⟨o, e, pr _ _ _ e⟩
  obtain ⟨a, b, c, d⟩ := replay
  exact ⟨one (by simp) (shake_is_served _).1 a (if_pos rfl) (if_pos rfl),
    one (by simp) (shake_is_served _).2 b (if_neg (by decide)) (if_neg (by decide)),
    one (by simp) (shake_is_served _).2 c (if_neg (by decide)) (if_neg (by decide)),
    one (by simp) (shake_is_served _).1 d (if_pos rfl) (if_pos rfl)⟩
end Vrf.Lattice.Exec
