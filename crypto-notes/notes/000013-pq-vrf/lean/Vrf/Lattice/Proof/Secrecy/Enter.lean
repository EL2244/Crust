import Vrf.Lattice.Proof.Claims.Setting
import Vrf.Lattice.Proof.Secrecy.EnterLaws
/-! # Into step 6 and out of it -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Streams Function Claims Qrom Vrf.Streams Core.Proof
variable (S : Step6) [NeZero S.P.q] (D : Player S.P Prop)

abbrev Hashed := Fin S.P.n6 → Ring S.P.Q
def cellOf (z : S.rerand.I) (K : Head S.P) : Bytes → Option Input := inputOf S.P (pkOf K (last7 S z)) 0 fun _ => []
def at7 (z : S.rerand.I) (K : Head S.P) (p : Bytes) (σ : S.P.Stream) : S.P.Stream := if p = point7 K then plant7 S z σ else σ
theorem at7_cell {z K p x} (h : cellOf S z K p = some x) : at7 S z K p = id := funext fun _ =>
  if_neg fun e => xofIn_ne_hashIn (show (2 : Fin 256) ≠ 3 by decide) (e.symm.trans (inputOf_some h))
theorem cell_one (z K p p' x) (h : cellOf S z K p = some x) (h' : cellOf S z K p' = some x) : p = p' :=
  (inputOf_some h).trans (inputOf_some h').symm
theorem noDraw_planted (z K p) : NoDraw (planted S z K p) := fun σ => by
  show NoDraw (match cellOf S z K p with | some x => _ | none => _)
  cases cellOf S z K p <;> first | trivial | exact fun _ => trivial
theorem eval_planted (z K p) (g) : Hop.eval g (planted S z K p) =
    at7 S z K p (((cellOf S z K p).map fun x => plantVec (g (.inl p)) (g (.inr (.hash x)))).getD (g (.inl p))) := by
  show Hop.eval g (match cellOf S z K p with | some x => _ | none => _) = _
  cases e : cellOf S z K p with
  | none => rfl
  | some x => rw [at7_cell S e]; rfl
theorem noDraw_patched {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (cell : Z → Option Z') (f z) :
    NoDraw (Apart.patched (V := V) (V' := V') cell f z) := fun σ => by
  show NoDraw (match cell z with | some x => _ | none => _)
  cases cell z <;> first | trivial | exact fun _ => trivial
theorem eval_patched {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (cell : Z → Option Z') (f z) (g : (c : Z ⊕ Z') → Two V V' c) :
    Hop.eval g (Apart.patched cell f z) = ((cell z).map fun c => f z c (g (.inl z)) (g (.inr c))).getD (g (.inl z)) := by
  show Hop.eval g (match cell z with | some x => _ | none => _) = _
  cases cell z <;> rfl

/-! ## Out -/
abbrev Ideal := Two (fun _ : Bytes => S.P.Stream) (Two (fun _ : Input => Hashed S) fun _ : Input => Value S.P)
abbrev Apart := Two (Valued S.P) fun _ : Input => Hashed S
def regroup : (Bytes ⊕ Input) ⊕ Input → Bytes ⊕ Input ⊕ Input | .inl (.inl p) => .inl p | .inl (.inr x) => .inr (.inr x) | .inr x => .inr (.inl x)
def reread : (c : (Bytes ⊕ Input) ⊕ Input) → Ideal S (regroup c) → Apart S c | .inl (.inl _), v | .inl (.inr _), v | .inr _, v => v
def valuedRun {P : Params} (D : Player P Prop) (K : Head P) (r : List Bool) (t : Blocks 1 P.bind) (v : P.Stream) : PMF Prop :=
  lazy (twoLaws (fun _ => unif P.Stream) fun _ => unif (Value P))
    ((whole D K t r).via (hand (fun p => call (R := Valued P) (.inl p)) (valued P))) (pin (V := Valued P) (.inl (point7 K)) v)
theorem law_ideal (z : S.rerand.I) (K r) (ν : (c : Input ⊕ Input) → PMF (Two (fun _ => Hashed S) (fun _ => Value S.P) c))
    (ν₁ : ∀ x, ν (.inl x) = unif _) (ν₂ : ∀ x, ν (.inr x) = unif _) (f : (c : Bytes ⊕ Rerand.Ask S.rerand.X) → Prog _ (Ideal S) (Both S c))
    (f₁ : ∀ p, f (.inl p) = call (R := Ideal S) (.inl p)) (f₂ : ∀ x, f (.inr (.hash x)) = call (R := Ideal S) (.inr (.inl x)))
    (f₃ : ∀ x, f (.inr (.request x)) = do
      let y ← call (R := Ideal S) (.inr (.inl x)); let w ← call (R := Ideal S) (.inr (.inr x)); pure (S.rerand.g x y w)) :
    (beside (rom S.P) (.random ν)).law (((whole D K (last7 S z) r).via
      (hand (planted S z K) fun x => call (R := Both S) (.inr (.request x)))).via f) =
    (unif S.P.Stream).bind fun σ => valuedRun D K r (last7 S z) (plant7 S z σ) := by
  let m : (c : Bytes ⊕ Input) → Valued S.P c → Valued S.P c := fun | .inl p => at7 S z K p | .inr _ => id
  let cell : Bytes ⊕ Input → Option Input := Sum.elim (cellOf S z K) fun _ => none
  let put : (c : Bytes ⊕ Input) → Input → Valued S.P c → Hashed S → Valued S.P c := fun | .inl _, _, σ, y => plantVec σ y | .inr _, _, w, _ => w
  have nf (c) : NoDraw (f c) := by
    rcases c with p | x | x
    exacts [f₁ p ▸ fun _ => trivial, f₂ x ▸ fun _ => trivial, f₃ x ▸ fun _ _ => trivial]
  have := law_mapped (ν := twoLaws (fun _ => unif S.P.Stream) fun _ => unif (Value S.P)) (V := Valued S.P) (.inl (point7 K)) m
    (fun | .inl p, c => funext fun _ => if_neg fun e => c (congrArg _ e) | .inr _, _ => rfl)
    ((whole D K (last7 S z) r).via (hand (fun p => call (R := Valued S.P) (.inl p)) (valued S.P)))
  refine .trans ?_ (this.trans (congrArg _ (funext fun σ => by simp only [m, at7, if_pos]; rfl)))
  rw [← Apart.law_patched (fun _ : Input => unif (Hashed S)) (cell := cell) (f := put)
    (fun | .inl p, .inl p', x, a, b => congrArg _ (cell_one S z K p p' x a b) | .inr _, _, _, a, _ | _, .inr _, _, _, a => by cases a)
    (fun | .inl p, x, _ => plantVec_unif | .inr _, _, a => by cases a), law_aside, law_random_two,
    ← Apart.rename (ν := twoLaws (fun _ => unif S.P.Stream) ν) (V := Ideal S) (e := regroup) (R := Apart S)
      (μ := twoLaws (twoLaws (fun _ => unif S.P.Stream) fun _ => unif (Value S.P)) fun _ => unif (Hashed S))
      (by rintro ((p | x) | x) ((p' | x') | x') e <;> simp_all [regroup]) (reread S)
      (fun | .inl (.inl _) => PMF.map_id _ | .inl (.inr x) => (PMF.map_id _).trans (ν₂ x) | .inr x => (PMF.map_id _).trans (ν₁ x))]
  refine (law_random_two ..).trans ?_
  rw [Env.law_random, Env.law_random, via_via (hand _ _) (fun z => m z <$> call z), via_via _ _ (whole ..), via_via _ _ (whole ..)]
  erw [via_via _ _ (whole ..)]
  refine law_via_congr (fun c => ?_) (fun c => ?_) (fun g c => ?_) _ _
  · exact Hop.noDraw_via (by rcases c with p | x; exacts [noDraw_planted S z K p, fun _ => trivial]) nf
  · exact Hop.noDraw_via (Hop.noDraw_via (Hop.noDraw_via (by rcases c with p | x <;> exact fun _ => trivial) fun _ _ => trivial)
      (noDraw_patched _ _)) fun _ _ => trivial
  · rcases c with p | x
    · refine ((Hop.eval_via ..).trans (eval_planted ..)).trans ?_
      simp only [hand, Hop.eval_via, f₁, f₂, Hop.eval_call, Hop.eval_map, eval_patched]; rfl
    · refine (congrArg (Hop.eval g) ((via_call f _).trans (f₃ x))).trans ?_
      simp only [hand, valued, Hop.eval_via, Hop.eval_call, Hop.eval_map, eval_patched, Hop.eval_bind]; rfl
theorem law_around {G : Type} {RG : G → Type} (E : Env G RG) (z : S.rerand.I) (f : (c : _) → Prog G RG (Both S c)) :
    E.law ((S.around.run D z).via f) = (heads S.P).bind fun K => (repeatsLaw S.P).bind fun r => E.law
      (((whole D K (last7 S z) r).via (hand (planted S z K) fun x => call (R := Both S) (.inr (.request x)))).via f) := by
  rw [((same_around S D z).via f).env_law]
  simp only [via_bind, via_sample, Env.law_sample_seq]
theorem ideal_eq : S.rerand.ideal (rom S.P) (S.around.run D) = (((unif (Wide S × (Fin S.P.bind → Ring S.Q'))).bind fun z =>
    (heads S.P).bind fun K => (repeatsLaw S.P).bind fun r => (unif S.P.Stream).bind fun σ =>
      valuedRun D K r (last7 S z) (plant7 S z σ)) True).toReal := by
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_sample_seq ..).trans (congrArg _ (funext fun z => ?_)))
  refine (law_aside ..).trans ((law_around S D _ z _).trans (congrArg _ (funext fun K => congrArg _ (funext fun r => ?_))))
  exact law_ideal S D z K r _ (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
theorem uniform_eq {P : Params} [NeZero P.q] (D : Player P Prop) : uniformGame P D = (((heads P).bind fun K => (repeatsLaw P).bind fun r =>
    (uniformT P.q 1 P.bind).bind fun t => (unif P.Stream).bind fun v => valuedRun D K r t v) True).toReal := by
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((law_aside ..).trans ?_)
  rw [(same_uniform D).env_law]
  simp only [Env.law_sample_seq]
  exact congrArg _ (funext fun K => congrArg _ (funext fun r => congrArg _ (funext fun t =>
    (law_random_two ..).trans (law_pin (V := Valued P) (.inl (point7 K)) _))))
theorem leave : Leave := fun S _ D _ _ _ _ _ _ => by
  beta_reduce
  rw [ideal_eq, uniform_eq, PMF.bind_comm]
  refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun K => ?_))
  rw [PMF.bind_comm]; refine congrArg _ (funext fun r => ext_mean fun φ => ?_)
  simp only [mean_bind]
  rw [mean_unif_prod, mean_comm, ← mean_last S]
  refine mean_congr _ fun u _ => ?_
  rw [mean_plantMat S.P, ← mean_matOf S]; rfl

/-! ## In -/
abbrev Real := Two (fun _ : Bytes => S.P.Stream) fun _ : Input => Hashed S
theorem law_real (ok : Ok S.P) (z : S.rerand.I) (K r) (s : S.Wide) (f : (c : Bytes ⊕ Rerand.Ask S.rerand.X) → Prog _ (Real S) (Both S c))
    (f₁ : ∀ p, f (.inl p) = call (R := Real S) (.inl p)) (f₂ : ∀ x, f (.inr (.hash x)) = call (R := Real S) (.inr x))
    (f₃ : ∀ x, f (.inr (.request x)) = (fun y => S.rerand.g x y (S.rerand.value s y)) <$> call (R := Real S) (.inr x)) :
    (beside (rom S.P) (.random fun _ => unif (Hashed S))).law (((whole D K (last7 S z) r).via
      (hand (planted S z K) fun x => call (R := Both S) (.inr (.request x)))).via f) =
    (unif S.P.Stream).bind fun σ => keyed D K r (last7 S z) (fun l => .of fun u => (s l u).valMinAbs) (plant7 S z σ) := by
  have nf (c) : NoDraw (f c) := by
    rcases c with p | x | x
    exacts [f₁ p ▸ fun _ => trivial, f₂ x ▸ fun _ => trivial, f₃ x ▸ fun _ => trivial]
  have := law_mapped (ν := fun _ => unif S.P.Stream) (point7 K) (at7 S z K) (fun _ c => funext fun _ => if_neg c)
    ((whole D K (last7 S z) r).via (hand call (fromKey (pkOf K (last7 S z)) fun l => .of fun u => (s l u).valMinAbs)))
  refine .trans ?_ (this.trans (congrArg _ (funext fun σ => by simp only [at7, if_pos]; rfl)))
  rw [← Apart.law_patched (fun _ : Input => unif (Hashed S)) (cell := cellOf S z K) (f := fun _ _ σ y => plantVec σ y)
    (cell_one S z K) (fun _ _ _ => plantVec_unif), law_aside, law_random_two]
  refine (law_random_two ..).trans ?_
  rw [Env.law_random, Env.law_random, via_via (hand _ _) (fun z => _ <$> call z), via_via _ _ (whole ..)]
  erw [via_via _ _ (whole ..)]
  refine law_via_congr (fun c => ?_) (fun c => ?_) (fun g c => ?_) _ _
  · exact Hop.noDraw_via (by rcases c with p | x; exacts [noDraw_planted S z K p, fun _ => trivial]) nf
  · exact Hop.noDraw_via (Hop.noDraw_via (by rcases c with p | x <;> exact fun _ => trivial) fun _ _ => trivial) (noDraw_patched _ _)
  · rcases c with p | x
    · refine ((Hop.eval_via ..).trans (eval_planted ..)).trans ?_
      simp only [hand, Hop.eval_via, f₁, f₂, Hop.eval_call, Hop.eval_map, eval_patched]; rfl
    · have c : cellOf S z K (hashIn S.P (pkOf K (last7 S z)) x 0 []) = some x := inputOf_hash ..
      refine (congrArg (Hop.eval g) ((via_call f _).trans (f₃ x))).trans ?_
      simp only [hand, fromKey, Hop.eval_via, Hop.eval_call, Hop.eval_map, eval_patched, c, at7_cell S c, id, Option.map_some,
        Option.getD_some, input_planted ok.long, ← valueIsDot S.P ok.fits]
      have : (fun l => Digest.Poly.map (Int.castRingHom (ZMod S.P.Q)) (liftVec (g (.inr x)) l)) = g (.inr x) :=
        funext fun l => Digest.Poly.ext fun u => by simp [liftVec]
      rw [this]; rfl
theorem real_law (ok : Ok S.P) : S.rerand.real (rom S.P) (S.around.run D) = ((S.rerand.χ.bind fun s => (heads S.P).bind fun K =>
    (repeatsLaw S.P).bind fun r => (unif S.P.Stream).bind fun σ =>
      keyed D K r (last7 S s.2.1) (fun l => .of fun u => (s.1 l u).valMinAbs) (plant7 S s.2.1 σ)) True).toReal := by
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_sample_seq ..).trans (congrArg _ (funext fun s => ?_)))
  refine (law_aside ..).trans ((law_around S D _ s.2.1 _).trans (congrArg _ (funext fun K => congrArg _ (funext fun r => ?_))))
  exact law_real S D ok s.2.1 K r s.1 _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
theorem real_eq (ok : Ok S.P) : S.rerand.real (rom S.P) (S.around.run D) = (((heads S.P).bind fun K => (repeatsLaw S.P).bind fun r =>
    (vecLaw tern S.P.n6).bind fun k => (vecLaw tern S.P.bind).bind fun e => (unif (Wide S)).bind fun M => (unif S.P.Stream).bind fun σ =>
      let z := (M, M.mulVec (modq _ k) + modq _ e); keyed D K r (last7 S z) k (plant7 S z σ)) True).toReal := by
  refine (real_law S D ok).trans (congrArg (fun p : PMF Prop => (p True).toReal) ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun K => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun r => ext_mean fun φ => ?_)
  have cut : vecLaw tern S.P.bind = (vecLaw tern (S.P.bind + S.M)).map fun v i => v (.castAdd _ i) := (each_castAdd ..).symm
  rw [cut, mean_bind]
  simp only [Step6.rerand, Step6.setting, ternaryVec, mean_bind, mean_bind', mean_pure', Common.mean_map]
  refine mean_congr _ fun k hk => ?_
  rw [key_modq S ok.big hk]; rfl
theorem enter : Enter := fun S _ D _ _ _ _ ok _ => by
  beta_reduce
  rw [real_eq S D ok, hyb, Env.Pr, law_hyb]
  refine (abs_apply_sub_le ..).trans (statDist_bind_right _ fun K _ => statDist_bind_right _ fun r _ => ?_)
  have : ((idealSecrets S.P).bind fun T => (unif S.P.Stream).bind fun v => keyed D K r (Binding.make (.draw _ _ _ S.P.q v) T).t T.k v) =
      (vecLaw tern S.P.n6).bind fun k => (vecLaw tern S.P.bind).bind fun e => (unif (Wide S)).bind fun M => (unif S.P.Stream).bind fun σ =>
        let v := plantMat σ (matOf S M); keyed D K r (Layer.make S.P.q (.draw _ _ _ S.P.q v) 0 (fun _ => e) k).t k v := by
    refine ext_mean fun φ => ?_
    simp only [mean_bind]
    refine (mean_secrets S.P fun k e => mean (unif _) fun v => mean (keyed D K r (Layer.make S.P.q (.draw _ _ _ S.P.q v) 0 e k).t k v) φ).trans ?_
    refine mean_congr _ fun k _ => mean_congr _ fun e _ => ?_
    rw [mean_plantMat S.P, ← mean_matOf S]
  rw [this]
  refine statDist_bind_right _ fun k _ => statDist_bind_right _ fun e _ => statDist_bind_right _ fun M _ => ?_
  refine (statDist_bind_of_bad _ {σ | RunsOut σ 0 S.P.q (256 * S.P.n6 * S.P.bind * 1)} fun σ _ h => ?_).trans
    (toReal_le_pow (Main.sets.2 _ ok.long (0, S.P.q, 256 * S.P.n6 * S.P.bind * 1) (by simp [uses])))
  show keyed D K r _ k _ = keyed D K r _ k _
  rw [(plant _ S.P.q 1 S.P.bind S.P.n6).2.2.1 σ _ h, last_honest]; rfl
end Vrf.Lattice.Secrecy
