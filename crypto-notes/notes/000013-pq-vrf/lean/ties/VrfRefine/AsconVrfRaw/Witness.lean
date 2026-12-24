import VrfRefine.AsconVrfRaw.Main
import VrfRefine.AsconVrf.Witness
/-! # The premises are met, and the first bytes are needed -/
noncomputable section
namespace VrfRefine.AsconVrfRaw.Witness
open Classical Aeneas Aeneas.Std Result Rust ascon_vrf Vrf.Symmetric.Coded AsconVrf Common
open AsconVrfHash (cipher)

/-- Some outside calls compute the tables of every G at all three sets, and they are the crate's own where these are the tables of
FIPS 202 and FIPS 197. -/
def Met : Prop := ∀ L, ∃ X : Oracle L → Ext, (∀ G s, Nonempty (@Computes (X G) s (tablesOf s G))) ∧
  ∀ G, (∀ s, tablesOf s G = AsconVrfHash.fips s) → X G = AsconVrfHash.crate
/-- The fast set reads the longest challenge. -/
@[reducible] def narrow {L} {G : Oracle L} [Ext] (i : Computes .fast (tablesOf .fast G)) (s : Size) : Computes s (tablesOf s G) :=
  { i with delta := fun h c => Aeneas.Std.WP.spec_mono (i.delta h c) fun _ e => funext fun j =>
      congrFun e ⟨j, j.2.trans_le (by cases s <;> decide)⟩ }
theorem premises_met : Met := fun L => by
  have all (G : Oracle L) : ∃ X, (∀ s, Nonempty (@Computes X s (tablesOf s G))) ∧
      ((∀ s, tablesOf s G = AsconVrfHash.fips s) → X = AsconVrfHash.crate) := by
    by_cases e : ∀ s, tablesOf s G = AsconVrfHash.fips s
    · exact ⟨_, fun s => e s ▸ AsconVrfHash.oracles_join s, fun _ => rfl⟩
    · exact (AsconVrf.Witness.computes_met .fast _).imp fun X h => ⟨fun s => h.map (@narrow L G X · s), fun a => (e a).elim⟩
  choose X h e using all
  exact ⟨X, h, e⟩
/-- A verifier that takes the proof for the output forks at every G, in one set and across sets. -/
def Loses : Prop := ∀ L (X : Ext) p, let C := (coded (L := L) X p).toVerifier.recode fun _ _ π => pure (some π)
  let C' := (anyCode (L := L) X).recode fun _ _ π => pure (some π.2)
  Avg (fun G => C.forks (.fixed G) fun _ => pure ((⟨.replicate 56 0, rfl⟩, .new _, []), [0])) 1 ∧
  Avg (fun G => C'.forks (.fixed G) fun _ => pure ((⟨.replicate 56 0, rfl⟩, .new _, .fast, []), .slow, [0])) 1
/-- For all outside calls, the code in the games returns what the translated calls return. -/
def Runs : Prop := ∀ L (X : Ext) p (k : vrf.SecretKey) x, let C := coded (L := L) X p; let pk := pub k.public_key (size p)
  (∀ π r, check p k.public_key x π = ok r → C.verify pk x (text π) = pure r ∧
    ∀ s, param s = p → (anyCode (L := L) X).verify ⟨pk.1, pk.2⟩ x (s, text π) = pure r) ∧
  (∀ y, k.evaluate x = ok y → C.eval pk (secret k.key) x = pure (some (bytes y.val))) ∧
  (∀ y π, Made k → k.prove p x = ok (y, π) → C.prove pk (secret k.key) x () = pure ((some (bytes π.bytes.val), ()), secret k.key)) ∧
  ∀ f : Array U8 33#usize → vrf.SecretKey, (∀ b, vrf.SecretKey.from_bytes b = ok (f b)) → C.keygen =
    (fun b => let k := f (arr 33#usize b); (pub k.public_key (size p), secret k.key)) <$> sample (unif (Fin 33 → Fin 256))
theorem code_runs : Runs := fun L X p k x => by
  have v π r (e : check p k.public_key x π = ok r) : (coded (L := L) X p).verify (pub k.public_key (size p)) x (text π) = pure r := by
    obtain ⟨w, ew, hw⟩ := Aeneas.Std.WP.spec_imp_exists (vec_spec (text π) (by simp [text]))
    have : w.deref = π := text_injective (by simpa [text] using hw)
    refine congrArg Prog.ret ?_
    rw [ew, bind_tc_ok, this, show arr 56#usize (fix 56 (pub k.public_key (size p))) = k.public_key from pub_injective (pub_arr _ _), e, got_ok]; rfl
  refine ⟨fun π r e => ⟨v π r e, fun s h => ?_⟩, fun y e => ?_, fun y π m e => ?_, fun f e => ?_⟩
  · subst h; exact v π r e
  · refine congrArg Prog.ret ?_
    rw [owner_self, e, bind_tc_ok, vrf.Output.to_bytes, bind_tc_ok, got_ok]
  · dsimp only
    rw [owner_self, if_pos m, e, bind_tc_ok, to_bytes_ok, bind_tc_ok, got_ok]; rfl
  · refine congrArg (Prog.draw _) (funext fun b => ?_)
    refine congrArg Prog.ret ?_
    rw [e, bind_tc_ok, vrf.SecretKey.impl.public_key, bind_tc_ok, got_ok]; rfl
/-- Without the first byte of each use, two points share a string. -/
def Tagged : Prop := ∀ s L β k, ¬ (Raw.single (B := Shake L) (fun _ => True) (Sum.map Prod.snd id) (cut (Use.bits s))).Sound β (Hashes.law s) k
theorem tags_needed : Tagged := fun _ _ _ _ h => by
  have := h.apart ⟨.inl (.first, []), trivial⟩ ⟨.inl (.second, []), trivial⟩ (.inl []) (.head _) (.head _)
  cases this
/-- Avg gives one value, and a sure event has the value 1. -/
def Pinned : Prop := ∀ L, (∀ (f : Oracle L → ℝ) u u', Avg f u → Avg f u' → u = u') ∧ Avg (L := L) (fun _ => 1) 1
theorem pinned : Pinned := fun L => ⟨fun _ _ _ ⟨v, e, h⟩ ⟨v', e', h'⟩ => by
    rw [← e, ← e', show v = v' from funext₂ fun a b => (h a b).2.symm.trans (h' a b).2], by
  have := (averages (L := L)).1 (pure True)
  simp only [Env.Pr, Env.law_pure] at this
  simpa using this⟩
theorem careless_loses : Loses := fun L X p => by
  constructor <;> refine (congrArg (Avg · 1) (funext fun G => ?_)).mp (pinned L).2
  all_goals
    show 1 = ((Env.fixed G).law (pure (_ ∧ _ ∧ _)) True).toReal
    rw [Env.law_pure]; simp
end VrfRefine.AsconVrfRaw.Witness
