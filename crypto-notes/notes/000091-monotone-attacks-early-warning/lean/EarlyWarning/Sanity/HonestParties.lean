import EarlyWarning.Statements.Sanity
import EarlyWarning.Sanity.Decapsulation
import EarlyWarning.Sanity.Queries

/-!
# Programs for the honest parties

They are written for simplicity. Key generation and encapsulation spend most of their time in asking `G` for the whole matrix.
-/

noncomputable section
namespace EarlyWarning
namespace Honest
open Matrix BerlekampWelch

theorem card_J : (Fintype.card (Fin J) : ℝ) = 15 := by rw [Fintype.card_fin, J_eq, Nat.cast_ofNat]

/-- One party's error vectors. -/
theorem samples_errors (α : Type) [Words α] : UsesHashes (fun _ (_ : α) => (χ t).iid (Fin J)) (2 ^ 34) :=
  (((samples_χ le_rfl).iid (Fin J)).mono (by rw [card_J]; norm_num)).usesHashes

theorem computes_syndromes : Computes (fun x : Square × (Fin J → ErrorVector) => syndromes x.1 x.2) (2 ^ 35) :=
  (Computes.pi fun i => computes_syndrome.comp_wiring fun x : Square × (Fin J → ErrorVector) => (x.1, x.2 i)).mono
    (by rw [card_J]; norm_num)

/-! ## Key generation -/

theorem runs_keyGen :
    RunsWithHashes ∅ (fun O (_ : Bool) => (unif Seed).bind fun seed => ((χ t).iid (Fin J)).map (keyGen O seed)) (2 ^ 38) := by
  have input : IsWiring fun x : (Seed × Square) × (Fin J → ErrorVector) => x := .id
  have publicKey := input.fst.fst.computes.pair (computes_syndromes.comp_wiring _ (input.fst.snd.prodMk input.snd))
  have keys := (samples_errors (Seed × Square)).map (publicKey.pair (.wiring fun x i l => x.2 i (.inl l)))
  have program := (Samples.unif (α := Bool) Seed).usesHashes.bind ((UsesHashes.G.bind keys).comp IsWiring.id.snd.computes)
  refine (program.congr fun O _ => rfl).runsWithHashes ?_
  rw [size_prod, size_publicKey]
  simp only [size_fun, size_fin, size_zmod, Fintype.card_fin]
  norm_num [J_eq, k_eq]

/-! ## Encapsulation -/

theorem computes_bodyOf :
    Computes (fun x : Square × Vectors × Secret × (Fin J → ErrorVector) => bodyOf x.1 x.2.1 x.2.2.1 x.2.2.2) (2 ^ 36) := by
  have input : IsWiring fun x : Square × Vectors × Secret × (Fin J → ErrorVector) => x := .id
  have c := computes_syndromes.comp_wiring _ (input.fst.transpose.prodMk input.snd.snd.snd)
  have y := Computes.pi fun i : Fin J => Computes.pi fun j : Fin J =>
    ((IsWiring.pi fun l => (input.snd.snd.snd.eval j).eval (.inl l)).computes.dotProduct (input.snd.fst.eval i).computes).add
      ((computes_encode.comp_wiring _ input.snd.snd.fst).wiring_comp fun codeword => codeword i j)
  refine ((c.pair y).congr fun _ => rfl).mono ?_
  rw [card_J, Fintype.card_fin, k_eq]
  norm_num

theorem runs_encapsulate :
    RunsWithHashes ∅ (fun O pk => (unif Secret).bind fun P => ((χ t).iid (Fin J)).map (encapsulate O pk P)) (2 ^ 38) := by
  have input : IsWiring fun x : ((PublicKey × Secret) × (Fin J → ErrorVector)) × Square => x := .id
  have body := computes_bodyOf.comp_wiring _ (input.snd.prodMk (input.fst.fst.fst.snd.prodMk (input.fst.fst.snd.prodMk input.fst.snd)))
  have hash := (UsesHashes.F.map (.wiring fun x : HashInput × Tag × Key => ((x.1.2.1, x.2.1), x.2.2))).comp
    (input.fst.fst.fst.computes.pair (body.pair input.fst.fst.snd.computes))
  have matrix := UsesHashes.G.comp (.wiring fun x : (PublicKey × Secret) × (Fin J → ErrorVector) => x.1.1.1)
  have program := (Samples.unif (α := PublicKey) Secret).usesHashes.bind ((samples_errors _).bind (matrix.bind hash))
  refine (program.congr fun O _ => rfl).runsWithHashes ?_
  rw [size_secret, size_prod, size_ciphertext]
  norm_num

/-! ## Decapsulation -/

/-- The entries `zᵢⱼ`. -/
def received (s : Vectors) (body : Body) : Entries := fun i j => body.2 i j - s i ⬝ᵥ body.1 j

theorem computes_received : Computes (fun x : Vectors × Body => received x.1 x.2) (2 ^ 24) := by
  have input : IsWiring fun x : Vectors × Body => x := .id
  refine (Computes.pi fun i : Fin J => Computes.pi fun j : Fin J => ((input.snd.snd.eval i).eval j).computes.sub
    ((input.fst.eval i).computes.dotProduct (input.snd.fst.eval j).computes)).mono ?_
  rw [card_J, Fintype.card_fin, k_eq]
  norm_num

theorem recover_eq (s : Vectors) (body : Body) :
    recover s body = if Fits (decode (received s body)) (received s body) then some (decode (received s body)) else none := by
  split_ifs with fits
  · exact recover_eq_some_iff.2 fits
  · exact dite_eq_right fun ⟨_, h⟩ => fits (fits_decode h)

theorem runs_decapsulate : RunsWithHashes ∅ (fun O (x : PublicKey × Vectors × Ciphertext) =>
    Law.pure ((decapsulate O x.1 x.2.1 x.2.2).isSome, (decapsulate O x.1 x.2.1 x.2.2).getD 0)) (2 ^ 38) := by
  have first : IsWiring fun x : PublicKey × Vectors × Ciphertext => x := .id
  have decoded := first.computes.pair
    ((IsWiring.id.computes.pair computes_decode).comp (computes_received.comp_wiring _ (first.snd.fst.prodMk first.snd.snd.fst)))
  have hash := UsesHashes.F.comp (.wiring fun x : (PublicKey × Vectors × Ciphertext) × Entries × Secret => (x.1.1, x.1.2.2.1, x.2.2))
  have last : IsWiring fun x : ((PublicKey × Vectors × Ciphertext) × Entries × Secret) × Tag × Key => x := .id
  have reject := ((IsWiring.const (false, (0 : Key))).comp last).computes
  have check := (computes_fits.comp_wiring _ last.fst.snd).ite ((last.snd.fst.computes.decideEq last.fst.fst.snd.snd.snd.computes).ite
    ((IsWiring.const true).prodMk last.snd.snd).computes reject) reject
  refine (((hash.map check).comp decoded).congr fun O x => ?_).runsWithHashes ?_
  · simp only [Law.map_pure, decapsulate, recover_eq]
    split_ifs with fits tag
    · rw [Option.bind_some, ite_eq_left tag, Option.isSome_some, Option.getD_some]
    · rw [Option.bind_some, ite_eq_right tag, Option.isSome_none, Option.getD_none]
    · rfl
  · norm_num

end Honest

theorem honest_parties_are_efficient : HonestPartiesAreEfficient :=
  ⟨Honest.runs_keyGen, Honest.runs_encapsulate, Honest.runs_decapsulate⟩

end EarlyWarning
