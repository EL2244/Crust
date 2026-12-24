import Vrf.Symmetric.Statement.NamedKeyed
import Vrf.Symmetric.Quantum.Proof.Named
/-! # Named hashes with keyed coins -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom
open Common hiding beside right
/-- Behind the swap, the prover on names is the prover on statements under the same key. -/
theorem namedUnder_via (L : LeanForm) (hs : L.sa = .hashed) (name σ : L.R.St → L.R.St) (κ s a w) (e : σ (name s) = s) :
    (namedUnder L name κ (s, a) w).via (hashedSubjects.relay (fun s => pure (σ s)) call) =
      Option.map (dress (O := L.ops)) <$> rekeyed (S := L.S) (X := L.X) (C := digests (S := L.S) L.R L.X) (sa := L.sa) (co := L.co) κ (s, a) w := by
  let L' : LeanForm := { L with co := L.co.rekey κ }
  have := prove_via (lean_blind L') (h := hashedSubjects.relay (fun s => pure (σ s)) call) (u := call) (fun z h => Subjects.relay_none _ h)
    (n := name) (n' := id) (x := (s, a)) (lean_sees L' hs (congrArg pure e)) w
  have := congrArg (Option.map (fun π : Proof (naming (S := L.S) L'.ops id) => (⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5,
    π.6.6, π.6.7⟩ : Proof (naming (S := L.S) L.ops name))) <$> ·) (this.trans (via_self _))
  refine (via_map ..).trans (.trans ?_ (this.trans ?_))
  · exact ((Functor.map_map ..).trans (congrArg (· <$> _) (funext fun π => by cases π <;> rfl))).symm
  · exact ((Functor.map_map ..).trans (congrArg (· <$> _) (funext fun π => by cases π <;> rfl))).symm
theorem AsconVrf.namedKeyed_ok (In G c z co) : (AsconVrf.namedKeyed In G c z co).Ok Pt.law 2 :=
  ⟨hashedSubjects_law, fun _ _ => ⟨rfl, two_pos, fun _ => trivial⟩,
    fun _ σ s w e => .of_eq (namedUnder_via (AsconVrf.lean In G c z co 0) rfl Stmt.name σ _ s _ w e)⟩
theorem AsconVrf.namedKeyedHolds (hA : AsconVrf.AtAscon) (hT : AsconVrf.Telling) (hF : AsconVrf.Telling128) (hS : LeanSalted)
    (hN : AsconVrf.Thin) : AsconVrf.NamedKeyed := fun In G c z co μ => by
  intro N L
  have f := AsconVrf.forms In G c z co .hashed (digests (S := L.S) _ _) id rfl
  have ok := f.1
  have u := AsconVrf.namedKeyed_ok In G c z co
  have o := namedOutputs _ _ _ _ _ _ Pt.law ok AsconVrf.tabled_law N 2 _ μ (unif _) (unif _) _ u (by positivity) AsconVrf.spread_block
  refine ⟨o.1, fun A q d h n m => ⟨?_, fun hc hG hf hz hb B => ?_⟩⟩
  · obtain ⟨s, v⟩ := AsconVrf.held N.Γ _ _ N.prove μ m
    have r (pk) : Law.Calls (Sum.elim AsconVrf.points fun _ => false) ((AsconVrf.hashFrame In (AsconVrf.Hashes In G c z co .hashed)).read pk) 1 :=
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    have := replies N
    have : ∀ c, Nonempty (Two (Two _ N.values.Reply) (fun _ : Bool × AsconVrf.Block => AsconVrf.Block) c) :=
      fun | .inl c => replies N c | .inr _ => inferInstance
    have k := AsconVrf.passed_counts (h := h + 1) ok (sends_iff.2 fun k => calls_of_drawn AsconVrf.full ((drawn_passing ..).symm ▸
      (((namedValues _ _ _ _ _ _ Pt.law ok AsconVrf.tabled_law N 2 (unif _) (unif _) u).2 _).2 n fun k => calls_drawn _ (sends_iff.1 s k)).1 k))
      (fun k => (((renamer_onZ N ok u).pass true).counted (v onZ true fun _ => rfl) s k).mono le_rfl le_rfl le_rfl (by omega))
      fun k => (((renamer_onG N u r fun _ _ => ⟨le_rfl, fun _ => trivial⟩).pass false).counted (v Sum.isLeft false fun _ => rfl) s k).mono
        le_rfl le_rfl le_rfl (by omega)
    refine AsconVrf.lands hA hT hF hN (fun pk => ?_) k.1 k.2.1 (k.2.2 1 1 r (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial)
    simp only [AsconVrf.Calling.real, AsconVrf.passedKeyed, drawn_passing, drawn_layer]; rfl
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  have hq := (hS L B ⟨hG, (AsconVrf.constraints In G.K).2.1, hf, hc⟩ hz (by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos hb)).2
  have c₁ k := counted_drawn (both Ascon.P) (m.1 k)
  have := o.2 _ A.real 1 1 q d h h n (f.2.2 _ _ hq).1 (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (c₁ k))
    (fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (c₁ k)) fun k => calls_drawn _ (sends_iff.1 m.2 k)
  have b := AsconVrf.bad_le (tabled_rom (Pt.law (R := L.R) (X := L.X)) (AsconVrf.tabled_law (In := In)))
  simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul, mul_one_div, h₁] at this
  exact this.trans (add_le_add (add_le_add (add_le_add le_rfl b) le_rfl) le_rfl)
end Vrf.Symmetric
