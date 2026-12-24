import VrfRefine.Raw.Witness
/-! # Pins: the claims read the code and the oracle -/
noncomputable section
namespace VrfRefine.Raw.Witness
open Common Vrf.Core
variable {S : Type} {B : S → Type} (E : Env S B)
/-- The model's own calls fit, and the games run the code's calls. -/
theorem coded_reads : (∀ T : Scheme S B, SchemeCode.Fits ⟨T.keygen, T.eval, T.prove, T.verify⟩ E ∧ ∀ c : SchemeCode T,
      c.scheme.keygen = c.keygen ∧ c.scheme.eval = c.eval ∧ c.scheme.prove = c.prove ∧ c.scheme.verify = c.verify) ∧
    (∀ T : Tag S B, TagCode.Fits ⟨T.keygen, T.eval, T.request, T.reply, T.check, T.prove, T.verify⟩ E ∧ ∀ c : TagCode T,
      c.tag.keygen = c.keygen ∧ c.tag.eval = c.eval ∧ c.tag.request = c.request ∧ c.tag.reply = c.reply ∧ c.tag.check = c.check ∧
        c.tag.prove = c.prove ∧ c.tag.verify = c.verify) ∧
    ∀ T : Ring S B, RingCode.Fits ⟨T.keygen, T.eval, T.prove, T.verify⟩ E ∧ ∀ c : RingCode T,
      c.ring.keygen = c.keygen ∧ c.ring.eval = c.eval ∧ c.ring.prove = c.prove ∧ c.ring.verify = c.verify := by
  have r {α} (p : Prog S B α) : Agree E p p := by first | exact .rfl | exact .refl .. | rfl | exact fun _ => rfl
  exact ⟨fun _ => ⟨⟨r _, fun _ _ _ => r _, fun _ _ _ _ => r _, fun _ _ _ => r _⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
    fun _ => ⟨⟨r _, fun _ _ _ => r _, fun _ => r _, fun _ _ => r _, fun _ _ => r _, fun _ _ _ _ => r _, fun _ _ _ => r _⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    fun _ => ⟨⟨r _, fun _ _ => r _, fun _ _ _ _ _ => r _, fun _ _ _ _ => r _⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩⟩
end VrfRefine.Raw.Witness
