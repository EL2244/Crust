import Vrf.Vole.QuantumHide.Cipher
/-! # Trees from an ideal cipher: pins of the game -/
noncomputable section
namespace Vrf.Vole.CipherWitness
open Classical Common Common.Subgaussian Gadget Shape Fintype Nizk Qrom
open scoped ENNReal
attribute [local implicit_reducible] hashed hashedFaker
variable {G α : Type} {RG : G → Type}

variable (F : CipherTree)
/-- The player reaches the side world, the hash for short salts, the cipher in both directions, the prover, and each hash but those of the tree. -/
theorem split_pin {P : Type} : let R := Ask.Reply (S := F.R.St) (W := Unit) (Two RG F.MoreAns) F.Ans P
    (∀ g, F.split (.other g) = call (R := R) (.other (.inl g))) ∧ (∀ c, F.split (.hash (.inr c)) = call (R := R) (.other (.inr c))) ∧
    (∀ s, F.split (.prove s ()) = call (R := R) (.prove s ())) ∧
    ∀ z, F.split (.hash (.inl z)) = call (R := R) (.hash z) ∨ (∃ σ p s, z = .node σ p s) ∨ ∃ σ i j s, z = .leaf σ i j s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun z => by cases z <;> first | exact .inl rfl | simp⟩
/-- Nodes and leaves are encryptions under the key seed ‖ A at the blocks B ‖ counter, and each other call passes. -/
theorem route_pin (t) : let d σ := val t (F.short (RG := RG) σ)
    let E σ s x : F.Seed := t (.inl (.inr (.inr ((s, (d σ).1), true, F.blk ((d σ).2, F.ctr x)))))
    (∀ σ p s, val t (F.route (.inr (.node σ p s))) = (E σ s (.inl (p, false)), E σ s (.inl (p, true)))) ∧
    (∀ σ i j s, val t (F.route (.inr (.leaf σ i j s))) = F.cut i fun n => E σ s (.inr (⟨i, j⟩, n))) ∧
    ∀ c, F.route (RG := RG) c = call c ∨ (∃ σ p s, c = .inr (.node σ p s)) ∨ ∃ σ i j s, c = .inr (.leaf σ i j s) := by
  refine ⟨fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun c => ?_⟩
  · simp only [CipherTree.route, CipherTree.enc, val_bind, val_pure]; rfl
  · simp only [CipherTree.route, CipherTree.enc, val_bind, val_map, val_all]; rfl
  · rcases c with c | z
    · exact .inl rfl
    · cases z <;> first | exact .inl rfl | simp
/-- The short salt is a hash of the statement with the sent part, or the sent part itself. -/
theorem short_pin : (F.sent = none → ∀ σ, F.short (RG := RG) σ = call (R := Two (Two RG F.MoreAns) F.Ans) (.inl (.inr (.inl σ)))) ∧
    ∀ ι, F.sent = some ι → ∀ s r, F.short (RG := RG) (F.name (s, r)) = pure (ι r) := by
  refine ⟨fun h σ => by rw [CipherTree.short, h]; rfl, fun ι h s r => ?_⟩
  have e : ∃ x, F.name x = F.name (s, r) := ⟨_, rfl⟩
  rw [CipherTree.short, h, Option.elim_some, dif_pos e, F.name.injective e.choose_spec]
/-- The world draws uniform short salts, a uniform permutation for each key, and uniform hashes. -/
theorem world_pin [Fintype F.Pts] (side : (g : G) → RG g) (q : F.Below RG Prop) : (F.world (.fixed side)).Pr q =
    (mean (unif (F.z.Salt → F.A × F.B)) fun D => mean (unif (F.Seed × F.A → Equiv.Perm F.Seed)) fun E => mean (pi Pt.law) fun g =>
      mean (fixed (Math.join (Math.join side (Math.join D fun x => Core.both (E x.1) x.2)) g) q) ind).toReal :=
  (F.world_pr ..).trans (F.inside_pr ..)
/-- A statement that comes again gets the first reply with no new proof, another statement gets a proof of its own, and other calls pass. -/
theorem remember_pin {Z St P : Type} {V : Z → Type} (s s' : St) : let ask s := call (R := Ask.Reply RG V P) (.prove s ())
    Prod.fst <$> (do pure (← ask s, ← ask s') : Asker RG V St Unit P _).serve remember [] =
      (if s = s' then (fun π => (π, π)) <$> ask s else do pure (← ask s, ← ask s')) ∧
    ∀ l, (∀ g, remember (.other g) l = (·, l) <$> call (R := Ask.Reply (S := St) (W := Unit) RG V P) (.other g)) ∧
      ∀ z, remember (.hash z) l = (·, l) <$> call (R := Ask.Reply (S := St) (W := Unit) RG V P) (.hash z) := by
  refine ⟨?_, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  show Prod.fst <$> (remember (.prove s ()) [] >>= fun r => remember (.prove s' ()) r.2 >>= fun r' => pure ((r.1, r'.1), r'.2)) = _
  by_cases e : s = s' <;> simp [remember, e] <;> rfl
end Vrf.Vole.CipherWitness
