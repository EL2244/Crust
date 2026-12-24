import Vrf.Transparency.Cipher.Statement.Counts
import Vrf.Transparency.Cipher.Main.Forms
import Vrf.Transparency.Quantum.Proof.Hidden.Lifts
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Vrf.Math Nets
theorem unmarked {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem formCounts : FormCounts := by
  intro dm g cap c b r Key Pub U Y S I _ C rel J e φ cov hb hc hJ Ψ np ns
  have v := ((coveredAt c 1 b hb).2.2 dm g cap r).1
  have law : Lawful Ψ.Γ Ψ.T np ns ns := by
    cases φ with
    | digests => have := (hashedDigests _ _ _ _ _ _ _ C e rel J r cov hJ).2.2; rw [v] at this; simp only [np, ns, Form.blocks, one_mul]; exact this
    | running w => have := (hashedRunning _ _ _ _ _ _ _ C e rel J w r cov hJ).2.2; rw [v] at this; simp only [np, ns, Form.blocks, one_mul]; exact this
    | trees K a salt short =>
      have := (cipherTrees _ K _ _ _ _ _ _ C e rel J a r 256 cov salt le_rfl hc (by norm_num) fun i => ⟨short i, (hJ i).2⟩).2.2
      rw [v] at this; exact this
    | numbered K a salt short =>
      have := ((numberedTrees _ K _ _ _ _ _ _ C e rel J).2 a r 256 cov salt le_rfl hc (by norm_num) fun i => ⟨short i, (hJ i).2⟩).2.2
      rw [v] at this; exact this
  refine ⟨law, fun G X U' Y' R _ _ _ _ N L pubs two t q d h a m n A hA => ?_⟩
  have := answers_of Ψ.E₀
  have tk : Takes (X := X) (Z := Ψ.Z) L Sum.isRight 0 0 := ⟨fun _ => ⟨unmarked _, unmarked _⟩, fun _ => le_rfl⟩
  obtain ⟨st, -, x⟩ := lifts G X U' Y' Key Pub _ _ _ S Prop R Ψ.V N L rel Ψ.Γ Ψ.T pubs Ψ.keep two t q d h a m n
  exact ⟨by simpa using ((x A).2 _ 0 0 hA tk).1 np law.prove,
    by simpa using ((x _).2 _ 0 0 (st A _ hA) tk).2.1 ns false law.simulate le_rfl⟩
theorem sealerCounts : SealerCounts := by
  intro X S C Sd _ _ _ _ _ long N _ c b ν ν' D a u l s q d h first o o' e dig le cutA cut hidden bit φ hb r Ψ γ A h1 h2 h3 h4
  have law := (formCounts 8 9 106 c b r _ _ _ _ _ _ _ _ _ e φ (coveredAt c 1 b hb).1 hb (by norm_num) fun i => ⟨by
    rcases i with n | _ | _ <;> exact inferInstanceAs (Finite (_ × _)), (asconRounds _ S long ν ν' D o o').2 i⟩).1
  have := answers_of Ψ.E₀
  have := (((hiddenLifts X _ S F320 _ C Sd _ _ Ψ.V N γ Ψ.T Ψ.keep dig le cutA cut first hidden bit a u l s _ A h1 h2 h3).1 .proofs
    Sum.isRight q d h (by rintro (((_ | _ | _) | _) | _) <;> rfl) h4).2 false law.simulate)
  simpa using this
end Vrf.Transparency.Post
