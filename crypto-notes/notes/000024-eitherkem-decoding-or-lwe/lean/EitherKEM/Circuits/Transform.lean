import EitherKEM.Circuits.Residues
/-!
# What the two components have in common

Both relabel their ciphertexts, hash a digest into the key, and decapsulate by encrypting again.
-/
noncomputable section
namespace EitherKEM.Circuits
open ShannonKEM.KEM
open Complexity (HasCirc IsProj len len_prod len_fun len_matrix len_bool len_F2)
open ShannonKEM (Bit Bits bitAt)

@[elab_as_elim] theorem at_levels {motive : Level → Prop} {L : Level} (listed : L ∈ levels)
    (one : motive level1) (three : motive level3) (five : motive level5) : motive L := by
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> assumption

/-- Checks an inequality between sizes by evaluating it for the three parameter sets. -/
macro "count_at " listed:term : tactic => `(tactic|
  (try simp only [len_prod, len_fun, len_matrix, len_bool, len_F2, len_residue, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Finset.card_univ, List.length_range]) <;>
  refine at_levels $listed ?_ ?_ ?_ <;> decide +kernel)

variable {α A B K PK CT Salt Body : Type} [Wired α] [Wired A] [Wired B] [Wired K] {s t m n : ℕ}

/-- The key hash, at the place of the last 64 bytes of the tag. -/
def tagPad (pkh : Bits (Fin 512)) : Bits (Salt ⊕ Fin 1856 ⊕ Body) :=
  0 ⧺ (fun i => if i.1 < 1344 then 0 else bitAt pkh (i.1 - 1344)) ⧺ 0

theorem hasCirc_add_tagPad [Finite PK] [Fintype Salt] [Fintype Body] (pkh : Circuit PK (Fin 512)) :
    HasCirc (fun p : Bits PK × Bits (Salt ⊕ Fin 1856 ⊕ Body) => p.2 + tagPad (pkh.eval p.1))
      (pkh.cost + len (Bits (Salt ⊕ Fin 1856 ⊕ Body))) := by
  have given := IsProj.id (α := Bits PK × Bits (Salt ⊕ Fin 1856 ⊕ Body))
  have pad : IsProj (tagPad (Salt := Salt) (Body := Body)) := (IsProj.const (0 : Bits Salt)).sumElim <|
    (IsProj.pi fun i : Fin 1856 => IsProj.ite (i.1 < 1344) (.const (0 : Bit))
      (isProj_bitAt (IsProj.id (α := Bits (Fin 512))) (i.1 - 1344))).sumElim (.const (0 : Bits Body))
  exact ((given.snd.hasCirc (s := 0)).add (pad.comp_circ (hasCirc_eval pkh (isProj_at given.fst)))).mono (by omega)

theorem hasCirc_digest [Finite PK] [Finite CT] (pkh : Circuit PK (Fin 512)) (digest : Circuit (Fin 512 ⊕ CT) (Fin 448))
    {pk : α → Bits PK} {ct : α → Bits CT} (hpk : IsProj pk) (hct : IsProj ct) :
    HasCirc (fun x => digest.eval (pkh.eval (pk x) ⧺ ct x)) (pkh.cost + digest.cost) :=
  have given := IsProj.id (α := α × Bits (Fin 512))
  (hasCirc_eval pkh (isProj_at hpk)).share (hasCirc_eval digest (isProj_at (given.snd.sumElim (hct.comp given.fst))))

/-- The end of a decapsulation: compare the two ciphertexts, and derive the key from the pre-key or from ζ. -/
theorem hashCircuit_compare [Fintype CT] {core : α → Bits CT} {ζ : α → Seed} {again : (A → B) → α → Seed × Bits CT}
    {derive : (A → B) → α × Seed → K} (hcore : IsProj core) (hζ : IsProj ζ) (hagain : HashCircuit again s m)
    (hderive : HashCircuit derive t n) :
    HashCircuit (fun H x => if (again H x).2 = core x then ((1 : Bits Unit), derive H (x, (again H x).1))
      else (0, derive H (x, ζ x))) (s + t + 4 * len (Bits CT) + 1000) (m + n) := by
  have given := IsProj.id (α := α × Seed × Bits CT)
  have same := Decides.eq given.snd.snd (hcore.comp given.fst)
  have valid := same.ite ((IsProj.const (1 : Bits Unit)).hasCirc (s := 0)) ((IsProj.const 0).hasCirc (s := 0))
  have secret := same.ite (given.snd.fst.hasCirc (s := 0)) ((hζ.comp given.fst).hasCirc (s := 0))
  have key := hderive.comp (.circuit ((given.fst.hasCirc (s := 0)).prodMk secret))
  refine ((hagain.share ((HashCircuit.circuit valid).prodMk key)).mono ?_ (by omega)).congr fun H x => ?_
  · simp only [len_fun, len_F2, Fintype.card_fin, Fintype.card_unit]
    omega
  · dsimp only
    split_ifs <;> rfl

end EitherKEM.Circuits
