import Selection.Proof.Compose.Main
import Games.N000006.Rom
import Games.Layer.Keyed
/-! Note 000008 on random oracles, key-only forgery and the threshold game. -/
open Sylvanite Faest Selection Games.N000006
namespace Games.N000008
variable (S : Selection.Scheme) {α : Type}

/-- The inputs of the hashes `g_j` and of the last hash, with their outputs. -/
abbrev Hashes : Faest.Sig := ⟨(Fin S.d × Bits) ⊕ (Bits × Bits × Fin S.c), SumR (fun _ => BitVec S.γ) fun _ => BitVec S.h⟩

instance : ∀ q, Fintype ((Hashes S).R q) | .inl _ | .inr _ => inferInstanceAs (Fintype (BitVec _))
instance : ∀ q, Nonempty ((Hashes S).R q) | .inl _ | .inr _ => inferInstanceAs (Nonempty (BitVec _))

/-- The other functions are `o`, and the hashes are oracles. -/
def fix (o : S.Others) : ∀ q : S.Query, Comp (Hashes S).Q (Hashes S).R (S.All.R q)
  | .other q => .pure (o q)
  | .g j x => Comp.ask (R := (Hashes S).R) (.inl (j, x))
  | .last ι μ c => Comp.ask (R := (Hashes S).R) (.inr (ι, μ, c))

/-- The chance of `true` when the hashes are one random oracle. -/
noncomputable abbrev wins (c : Comp (Hashes S).Q (Hashes S).R Bool) : ℝ := (rom (unif (Hashes S).R) c true).toReal

/-- `probWith` answers the queries by a function. -/
theorem probWith_eq (F : S.Functions) (p : Prog S.All Bool) : (S.probWith F p : ℝ) = ((dice p).eval F true).toReal := by
  rw [Scheme.probWith, prob_eq, law_fixed]

def cache : Log (Hashes S).Q (Hashes S).R → S.Cache
  | [] => {}
  | ⟨.inl x, y⟩ :: L => { cache L with g := (x, y) :: (cache L).g }
  | ⟨.inr x, y⟩ :: L => { cache L with last := (x, y) :: (cache L).last }

theorem get_cache (L : Log (Hashes S).Q (Hashes S).R) :
    (∀ x, (cache S L).g.lookup x = L.get (.inl x)) ∧ ∀ x, (cache S L).last.lookup x = L.get (.inr x) := by
  induction L with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons e L ih =>
    rcases e with ⟨x' | x', y⟩ <;> refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases e : x = x'
      · subst e; simp [cache, Log.get]
      · rw [cache, List.lookup, beq_eq_false_iff_ne.2 e, ih.1]; exact (List.dlookup_cons_ne L ⟨.inl x', y⟩ (by simpa using e)).symm
    · exact (ih.2 x).trans (List.dlookup_cons_ne L ⟨.inl x', y⟩ (by simp)).symm
    · exact (ih.1 x).trans (List.dlookup_cons_ne L ⟨.inr x', y⟩ (by simp)).symm
    · by_cases e : x = x'
      · subst e; simp [cache, Log.get]
      · rw [cache, List.lookup, beq_eq_false_iff_ne.2 e, ih.2]; exact (List.dlookup_cons_ne L ⟨.inr x', y⟩ (by simpa using e)).symm

theorem eval_bits {T : Faest.Sig} (F : ∀ q, T.R q) (n) : (dice (S := T) (Prog.bits n)).eval F = PMF.uniformOfFintype _ :=
  ((same_bits n).eval F).trans (PMF.bind_pure _)

/-- `probROM` is the chance under the random oracle of note 000005. -/
theorem probROM_eq (o : S.Others) (p : Prog S.All Bool) : (S.probROM o p : ℝ) = wins S ((dice p).subst (fix S o)) := by
  rw [Scheme.probROM, Scheme.probOthers, prob_eq, law_fixed, wins, rom, run_subst]
  simp only [bind, pure, dice_bind, dice_sim, eval_bind, eval_sim, dice, Comp.eval]
  rw [show ({} : S.Cache) = cache S [] from rfl, ← run_map (cache S) fun q L => (fix S o q).run (ro (unif (Hashes S).R)) L, PMF.bind_map]
  · rfl
  · rintro (q | ⟨j, x⟩ | ⟨ι, μ, c⟩) L
    · simp [fix, Comp.run, Scheme.lazy, dice, Comp.eval, PMF.pure_map, pure]
    · simp only [fix, Comp.ask, Comp.run, Scheme.lazy, (get_cache S L).1, ro]
      cases L.get (.inl (j, x)) with
      | some y => simp [PMF.pure_map, dice, Comp.eval, pure]
      | none => simp only [bind, pure, dice_bind, eval_bind, eval_bits, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map]; rfl
    · simp only [fix, Comp.ask, Comp.run, Scheme.lazy, (get_cache S L).2, ro]
      cases L.get (.inr (ι, μ, c)) with
      | some y => simp [PMF.pure_map, dice, Comp.eval, pure]
      | none => simp only [bind, pure, dice_bind, eval_bind, eval_bits, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map]; rfl

/-- A selection signature on strings, as a scheme over all its functions. It signs with the sampler of the box, or of the owner. -/
noncomputable def scheme (owner : Bool := false) : Games.Scheme S.Query S.All.R Bits S.PK S.Key S.Signature where
  keygen := dice (S.others S.gen)
  sign pk w μ := dice ((S.others (S.preBy owner pk w)).bind fun p => S.fin p μ)
  verify pk μ σ := dice (S.check pk μ σ)

/-- Key-only forgery is the standard game without signing queries. -/
theorem nma_eq (B : S.PK → Prog S.All (Bits × S.Signature)) : dice (S.nmaGame B) = (scheme S).nma fun pk => dice (B pk) := by
  simp only [Scheme.nmaGame, Games.Scheme.nma, scheme, bind, dice_bind]

/-- The same under the random oracle: a forger of the note is a standard forger that computes the other functions itself. -/
theorem nma_rom (o : S.Others) (B : S.PK → Prog S.All (Bits × S.Signature)) :
    (S.probROM o (S.nmaGame B) : ℝ) = wins S (((scheme S).subst (fix S o)).nma fun pk => (dice (B pk)).subst (fix S o)) := by
  rw [probROM_eq, nma_eq, Scheme.nma_subst]

variable (G : Protocol)

/-- The scheme on messages that an owner of the key runs alone. -/
noncomputable def owner : Games.Scheme G.S.Query G.S.All.R Bits G.S.PK G.S.Key G.S.Signature where
  keygen := dice (G.S.others G.S.gen)
  sign pk w m := dice (G.ownerSign pk w m)
  verify pk m σ := dice ((G.S.others (G.mu m)).bind fun μ => G.S.check pk μ σ)

abbrev Std : Faest.Sig := ⟨G.S.Query ⊕ Bits, SumR G.S.All.R fun _ => G.S.Signature⟩

/-- A standard forger in the threshold game: it calls the functions and the owner. -/
def toGame (A : G.S.PK → Prog (Std G) (Bits × G.S.Signature)) : G.Forger := fun pk =>
  (A pk).lift (S := Std G) fun | .inl q => Prog.ask (S := G.Api) (.fn q) | .inr m => Prog.ask (S := G.Api) (.sign m)

theorem sim_call (f : Protocol.Prf G) (p : Prog G.S.All α) (s) :
    (dice (G.call p)).sim (fun q s => dice (G.realPrf f q s)) s = (dice p).bind fun a => .pure (a, s) := by
  rw [Protocol.call, dice_lift, sim_subst]; exact sim_pass ..

/-- The threshold game contains existential forgery against the owner. -/
theorem game_eq (f : Protocol.Prf G) (A : G.S.PK → Prog (Std G) (Bits × G.S.Signature)) :
    dice (G.game f (toGame G A)) = (owner G).euf fun pk => dice (A pk) := by
  simp only [Protocol.game, Protocol.withPrf, Protocol.experiment, Protocol.play, toGame, bind, pure, dice_bind, dice_sim, sim_bind, sim_call,
    bind_assoc, Comp.bind, dice, Comp.sim, dice_lift, sim_subst, Scheme.euf, Scheme.forge]
  erw [sim_call, bind_assoc]
  refine congrArg (Comp.bind (dice (G.S.others G.S.gen))) (funext fun k => ?_)
  simp only [Comp.bind]
  let st (l : List (Bits × G.S.Signature)) : Protocol.State G := { owned := l.map (·.1), hashed := l.map (·.1) }
  let h (q : (Std G).Q) (l) : Comp G.PrfSig.Q G.PrfSig.R ((Std G).R q × List (Bits × G.S.Signature)) :=
    ((owner G).signer k.1 k.2 q l).subst fun q => Comp.ask (R := G.PrfSig.R) (.fn q)
  rw [show ({} : Protocol.State G) = st [] from rfl, sim_map st h, sim_bind, bind_assoc, sim_sim h _ ((owner G).signer k.1 k.2), bind_assoc]
  · refine congrArg _ (funext fun o => ?_)
    simp only [Comp.bind, Comp.sim]
    erw [sim_call]
    simp only [Comp.bind, Comp.sim, Protocol.wins, Protocol.forged, bind, pure, dice_bind, bind_assoc, dice, owner]
    congr; funext μ; congr; funext v; congr 1
    rw [Bool.eq_iff_iff]; simp [st, Protocol.signed, Protocol.singleUse, and_comm]
  · intro q l; rw [sim_subst]; exact sim_pass ..
  · rintro (q | m) l
    · rfl
    · simp only [h, Prog.ask, dice, Comp.sim, Protocol.oracles, bind, pure, dice_bind, bind_assoc, Comp.bind, Protocol.call, dice_lift,
        Scheme.signer, subst_bind, Comp.subst, owner]
      rfl

/-- A standard forger under the random oracle calls only the hashes and the owner. -/
def toGameRom (A : G.S.PK → Dice ((Hashes G.S).Q ⊕ Bits) (SumR (Hashes G.S).R fun _ => G.S.Signature) (Bits × G.S.Signature)) : G.Forger :=
  toGame G fun pk => (A pk).lift (S := ⟨_, SumR (Hashes G.S).R fun _ : Bits => G.S.Signature⟩) fun
    | .inl (.inl (j, x)) => Prog.ask (S := Std G) (.inl (.g j x))
    | .inl (.inr (ι, μ, c)) => Prog.ask (S := Std G) (.inl (.last ι μ c))
    | .inr m => Prog.ask (S := Std G) (.inr m)

/-- The same under the random oracle. -/
theorem game_rom (o : G.S.Others) (f : Protocol.Prf G) (A) :
    (G.S.probROM o (G.game f (toGameRom G A)) : ℝ) = wins G.S (((owner G).subst (fix G.S o)).euf fun pk => dice (A pk)) := by
  rw [probROM_eq, toGameRom, game_eq, Scheme.euf, Scheme.forge_subst]
  simp only [dice_lift, subst_subst]
  congr; funext pk
  refine (congrArg (Comp.subst · (dice (A pk))) (funext ?_)).trans (subst_ask _)
  rintro ((⟨j, x⟩ | ⟨ι, μ, c⟩) | m) <;> rfl

theorem atMost_toGameRom (A) (pk) (w : Protocol.Call G → Bool) (n) : (toGameRom G A pk).AtMost w n ↔ (dice (A pk)).Cost
    (fun q => (w (q.elim (fun q => .fn (q.elim (fun x => .g x.1 x.2) fun x => .last x.1 x.2.1 x.2.2)) .sign)).toNat) n := by
  rw [← dice_cost, toGameRom, toGame, Prog.lift_lift, ← Prog.bind_pure' (Prog.lift ..)]
  exact atMost_lift (S := ⟨_, SumR (Hashes G.S).R fun _ : Bits => G.S.Signature⟩) (S' := G.Api) _ _ (fun | .inl (.inl _) | .inl (.inr _) | .inr _ => Equiv.refl _)
    (by rintro ((⟨j, x⟩ | ⟨ι, μ, c⟩) | m) <;> rfl) w id _ n

/-- The note's bound holds for the standard game against the owner, and all forgers with dice. -/
theorem owner_bound (hG : G.Valid) (hc : G.corrupt.length < G.t) (o f sim p) (hp : G.S.Unpredictable o sim p) (A) (q qs : ℕ)
    (hA : ∀ pk, (dice (A pk)).Cost hashes q ∧ (dice (A pk)).Cost signs qs) :
    wins G.S (((owner G).subst (fix G.S o)).euf fun pk => dice (A pk)) ≤ G.boundROM o f sim p (toGameRom G A) ⟨q, qs, 0, 0, 0⟩ := by
  rw [← game_rom G o f, Rat.cast_le]
  refine Protocol.unforgeableROM G hG hc o f sim p hp _ _ fun pk => ?_
  simp only [atMost_toGameRom]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert (hA pk).1 using 2 with q; rcases q with (_ | _) | _ <;> rfl
  · convert (hA pk).2 using 2 with q; rcases q with _ | _ <;> rfl
  all_goals convert cost_zero _ using 2 with q; rcases q with _ | _ <;> rfl

/-- The same for forgers that also call the other functions, as one forger for all ciphers does. -/
theorem owner_bound_all (hG : G.Valid) (hc : G.corrupt.length < G.t) (o f sim p) (hp : G.S.Unpredictable o sim p)
    (A : G.S.PK → Prog (Std G) (Bits × G.S.Signature)) (q qs : ℕ)
    (hA : ∀ pk, (dice (A pk)).Cost (Sum.elim (fun q => q.isHash.toNat) fun _ => 0) q ∧ (dice (A pk)).Cost signs qs) :
    wins G.S (((owner G).euf fun pk => dice (A pk)).subst (fix G.S o)) ≤ G.boundROM o f sim p (toGame G A) ⟨q, qs, 0, 0, 0⟩ := by
  rw [← game_eq G f, ← probROM_eq, Rat.cast_le]
  refine Protocol.unforgeableROM G hG hc o f sim p hp _ _ fun pk => ?_
  have h (w : Protocol.Call G → Bool) (n) : (toGame G A pk).AtMost w n ↔ (dice (A pk)).Cost (fun q => (w (q.elim .fn .sign)).toNat) n := by
    rw [← dice_cost, toGame, ← Prog.bind_pure' (Prog.lift ..)]
    exact atMost_lift (S := Std G) (S' := G.Api) _ _ (fun | .inl _ | .inr _ => Equiv.refl _) (by rintro (_ | _) <;> rfl) w id _ n
  simp only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert (hA pk).1 using 2 with q; rcases q with _ | _ <;> rfl
  · convert (hA pk).2 using 2 with q; rcases q with _ | _ <;> rfl
  all_goals convert cost_zero _ using 2 with q; rcases q with _ | _ <;> rfl

end Games.N000008
