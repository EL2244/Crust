import Games.Layer.Challenge
import Games.Layer.Once
import Games.Layer.Rolled
/-! With public key, oracle and function as one function, the games of `Challenge.lean` are the standard ones. -/
open Sylvanite ENNReal
namespace Games
variable {Q K D A V α : Type} (gen : PMF K) (pub : K → A)

/-- The key holds the table of the oracle. The inputs name the public key, a value of the oracle or a value of `f`. -/
def folded (f : K → (Q → A) → D → A) (k : K × (Q → A)) : Unit ⊕ Q ⊕ D → A
  | .inl _ => pub k.1
  | .inr (.inl q) => k.2 q
  | .inr (.inr d) => f k.1 k.2 d

/-- `C` asks for the public key first. It types the values of the function as `V`, into which `ι` maps. -/
def flat (ι : A → V) (C : A → Comp (Q ⊕ D) (SumR (fun _ => A) fun _ => V) α) : Comp (Unit ⊕ Q ⊕ D) (fun _ => A) α :=
  .query (.inl ()) fun p => (C p).subst fun
    | .inl q => .query (.inr (.inl q)) .pure
    | .inr d => .query (.inr (.inr d)) fun a => .pure (ι a)

/-- The way back, for programs with dice and a map `ρ` that undoes `ι`. -/
def unflat (ρ : V → A) (B : Dice (Unit ⊕ Q ⊕ D) (fun _ => A) α) (p : A) : Dice (Q ⊕ D) (SumR (fun _ => A) fun _ => V) α :=
  Faest.Prog.lift (S := ⟨_, fun _ => A⟩) (S' := ⟨_, SumR (fun _ => A) fun _ => V⟩) (fun
    | .inl _ => .pure p
    | .inr (.inl q) => .query (.inl q) .pure
    | .inr (.inr d) => .query (.inr d) fun v => .pure (ρ v)) B

variable {ι : A → V} {ρ : V → A}

theorem flat_cost {w m n} {C : A → Comp (Q ⊕ D) (SumR (fun _ => A) fun _ => V) α} (h : ∀ p, (C p).Cost (Sum.elim (fun _ => w) fun _ => m) n) :
    (flat ι C).Cost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => w) fun _ => m)) n :=
  cost_query.2 ⟨Nat.zero_le _, fun p => cost_subst (by rintro (q | d) <;> exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩) (h p)⟩

theorem unflat_cost {w m n} {B : Dice (Unit ⊕ Q ⊕ D) (fun _ => A) α} (h : (dice B).Cost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => w) fun _ => m)) n) (p) :
    (dice (unflat ρ B p)).Cost (Sum.elim (fun _ => w) fun _ => m) n := by
  rw [unflat, dice_lift]
  refine cost_subst ?_ h
  rintro (_ | q | d)
  exacts [.pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]

theorem flat_unflat (h : ∀ a, ρ (ι a) = a) (B : Dice (Unit ⊕ Q ⊕ D) (fun _ => A) α) : flat ι (fun p => dice (unflat ρ B p)) =
    .query (.inl ()) fun p => (dice B).subst fun | .inl _ => .pure p | .inr q => .ask (.inr q) := by
  simp only [flat, unflat, dice_lift, subst_subst]
  congr; funext p; congr; funext q
  rcases q with _ | q | d <;> simp [dice, Comp.subst, Comp.bind, Comp.ask, h]

theorem unflat_real (h : ∀ a, ρ (ι a) = a) (key : PMF K) (G : K → Unit ⊕ Q ⊕ D → A) (B : Dice (Unit ⊕ Q ⊕ D) (fun _ => A) α) :
    prfReal key G (flat ι fun p => dice (unflat ρ B p)) = prfReal key G (dice B) := by
  simp only [flat_unflat h, prfReal, Comp.eval]
  congr; funext k
  exact eval_subst _ _ _ (by rintro (_ | q) <;> rfl) _

variable [DecidableEq Q] [DecidableEq D] [DecidableEq (Unit ⊕ Q ⊕ D)] [Fintype A] [Nonempty A]

theorem unflat_ideal (h : ∀ a, ρ (ι a) = a) (B : Dice (Unit ⊕ Q ⊕ D) (fun _ => A) α) :
    prfIdeal (flat ι fun p => dice (unflat ρ B p)) = prfIdeal (dice B) := by
  simp only [flat_unflat h, prfIdeal, rom, Comp.run, PMF.map_bind, run_subst]
  rw [← ro_early _ (.inl ()) (dice B)]
  simp only [ro, show Log.get ([] : Log (Unit ⊕ Q ⊕ D) fun _ => A) (.inl ()) = none from rfl, PMF.bind_map]
  refine congrArg _ (funext fun p => ?_)
  refine run_rel _ (fun L L' => L' = L ∧ Log.get L (.inl ()) = some p) ?_ (asks_true _) ⟨rfl, by simp [get_head]⟩
  rintro (_ | q) _ L - ⟨rfl, e⟩
  · exact ⟨Unit, PMF.pure (), fun _ => p, fun _ => L, fun _ => L, by simp [Comp.run, PMF.pure_map], by simp only [ro, e, PMF.pure_map], fun _ => ⟨rfl, e⟩⟩
  · obtain ⟨o, b, e₁, -⟩ := ro_step (PMF.uniformOfFintype A) L L (x := .inr q) rfl
    refine ⟨A, o, id, _, _, (PMF.bind_pure _).trans e₁, e₁, fun a => ⟨rfl, ?_⟩⟩
    cases b <;> simp [get_head, e]

/-- For a function `f` of key and table, the game with the key is the real game for `folded`, with the table on any large enough finite set
and constant outside it. -/
theorem flat_real {F : K → D → Comp Q (fun _ => A) V} {f} (hF : ∀ k H d, (F k d).eval H = PMF.pure (ι (f k H d)))
    {C : A → Comp (Q ⊕ D) (SumR (fun _ => A) fun _ => V) α} (h : Rolls (withKey gen pub F C)) : ∃ S₀ : Finset Q, ∀ S ⊇ S₀, rom (unif _) (withKey gen pub F C) =
      prfReal (gen.bind fun k => (PMF.uniformOfFintype (S → A)).map (k, ·)) (fun k => folded pub f (k.1, beyond S k.2)) (flat ι C) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨S₀, w⟩ := exists_within c
  refine ⟨S₀, fun S le => ?_⟩
  simp only [← h.rom, rom_within (w.mono le), h.eval]
  simp only [withKey, prfReal, flat, Comp.eval, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  congr; funext k; congr; funext H
  let G : ∀ q : Q ⊕ D, SumR (fun _ => A) (fun _ => V) q | .inl q => beyond S H q | .inr d => ι (f k (beyond S H) d)
  exact (eval_subst _ _ G (by rintro (q | d); exacts [rfl, hF ..]) _).trans (eval_subst _ _ G (by rintro (q | d) <;> rfl) _).symm

/-- With a uniform public key, the game with the random function is the ideal game. -/
theorem flat_ideal (hp : gen.map pub = PMF.uniformOfFintype A) (C : A → Comp (Q ⊕ D) (SumR (fun _ => A) fun _ => V) α) :
    rom (unif _) (withTable gen pub ((PMF.uniformOfFintype A).map ι) C) = prfIdeal (flat ι C) := by
  simp only [rom, withTable, prfIdeal, flat, Comp.run, PMF.map_bind, run_fst, run_sim, PMF.map_comp, run_subst]
  simp only [ro, show Log.get ([] : Log (Unit ⊕ Q ⊕ D) fun _ => A) (.inl ()) = none from rfl, PMF.bind_map, unif]
  refine Eq.trans ?_ (congrArg (PMF.bind · _) hp)
  rw [PMF.bind_map]
  congr; funext k
  refine run_rel _ (fun u L => (∀ q, Log.get u.2 q = Log.get L (.inr (.inl q))) ∧ ∀ d, Log.get u.1 d = (Log.get L (.inr (.inr d))).map ι) ?_ (asks_true _)
    ⟨fun _ => by simp [get_head]; rfl, fun _ => by simp [get_head]; rfl⟩
  rintro (q | d) ⟨T, L⟩ L' - ⟨h, h'⟩
  · obtain ⟨o, b, e₁, e₂, -⟩ := ro_step (PMF.uniformOfFintype A) L L' (h q)
    refine ⟨A, o, id, fun a => (T, if b then ⟨q, a⟩ :: L else L), _, ?_, (PMF.bind_pure _).trans e₂, fun a => ?_⟩
    · simp only [Comp.run]; erw [e₁]; simp [PMF.map, Function.comp_def]
    · cases b
      exacts [⟨h, h'⟩, ⟨fun x => by simp [get_head, h], fun x => by simp [get_head, h']⟩]
  · have e := h' d
    simp only [Comp.run, ro, e]
    cases Log.get L' (.inr (.inr d)) with
    | some a => exact ⟨Unit, PMF.pure (), fun _ => ι a, fun _ => (T, L), fun _ => L', by simp [PMF.pure_map], by simp [PMF.pure_map], fun _ => ⟨h, h'⟩⟩
    | none => exact ⟨A, PMF.uniformOfFintype A, ι, fun a => (⟨d, ι a⟩ :: T, L), fun a => ⟨.inr (.inr d), a⟩ :: L', by simp [PMF.map, Function.comp_def],
        by simp [PMF.map, Function.comp_def], fun a => ⟨fun x => by simp [get_head, h], fun x => by by_cases c : x = d <;> simp [get_head, h', c]⟩⟩

end Games
