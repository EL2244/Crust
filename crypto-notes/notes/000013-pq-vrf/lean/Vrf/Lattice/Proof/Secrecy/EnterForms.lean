import Vrf.Lattice.Proof.Secrecy.EnterPlay
/-! # The games around step 6, with their draws made first -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Streams Function Claims Qrom
variable {P : Params} {G : Type} {RG : G → Type} {α β γ : Type}

def setA (A : Shared P) (K : Head P) : Head P :=
  ⟨⟨K.K1.t, A.A1⟩, ⟨K.K2.t, A.A2⟩, ⟨K.K3.t, A.A3⟩, ⟨K.K4.t, A.A4⟩, ⟨K.K5.t, A.A5⟩, ⟨K.K6.t, A.A6⟩⟩
def point7 (K : Head P) : Bytes := xofIn P 2 K.bytes
def pkOf (K : Head P) (t : Blocks 1 P.bind) : Bytes := K.bytes ++ encodeT P.q t
/-- The run once t_1 to t_7 and the repeats are drawn. -/
def whole (D : Player P Prop) (K : Head P) (t : Blocks 1 P.bind) (r : List Bool) : Prog (Bytes ⊕ Input) (Told P) Prop := do
  let A ← left (shared P); let σ ← call (R := Told P) (.inl (point7 K))
  play D ⟨setA A K, ⟨t, .draw _ _ _ P.q σ⟩, r⟩
theorem via_whole (D : Player P Prop) (K t r) (H : Bytes → Prog G RG P.Stream) (sec) : (whole D K t r).via (hand H sec) =
    (shared P).via H >>= fun A => H (point7 K) >>= fun σ => (play D ⟨setA A K, ⟨t, .draw _ _ _ P.q σ⟩, r⟩).via (hand H sec) := by
  simp only [whole, left, via_bind, via_via, via_call, hand]
theorem shared_congr {H H' : Bytes → Prog G RG P.Stream} (e : ∀ d, H (xofIn P 0 d) = H' (xofIn P 0 d)) :
    (shared P).via H = (shared P).via H' := by
  simp only [shared, xof, via_map, via_each, via_call, e]
theorem inputOf_hash (pk : Bytes) (x : Input) : inputOf P pk 0 (fun _ => []) (hashIn P pk x 0 []) = some x := by
  have h : ∃ x', hashIn P pk x 0 [] = hashIn P pk x' 0 [] := ⟨x, rfl⟩
  rw [inputOf, dif_pos h, ← ((hashIn_inj rfl).1 h.choose_spec).2.1]
theorem inputOf_some {pk p : Bytes} {x : Input} (h : inputOf P pk 0 (fun _ => []) p = some x) : p = hashIn P pk x 0 [] := by
  unfold inputOf at h; split_ifs at h with c; cases h; exact c.choose_spec
theorem inputOf_xof {pk d : Bytes} {t : Fin 256} (h : t ≠ 3) : inputOf P pk 0 (fun _ => []) (xofIn P t d) = none :=
  dif_neg fun ⟨_, e⟩ => xofIn_ne_hashIn h e
theorem pull (a : Prog G RG α) (μ : PMF β) (f : α → β → Prog G RG γ) :
    (a >>= fun b => sample μ >>= f b).Same (sample μ >>= fun c => a >>= fun b => f b c) :=
  (Prog.Same.sample_comm μ a fun c b => f b c).symm
variable [NeZero P.q]
variable (P) in
def heads : PMF (Head P) := uniformHead P (.draw P fun _ _ => 0)
theorem uniformHead_eq (A : Shared P) : uniformHead P A = (heads P).map (setA A) :=
  ext_mean fun φ => by simp only [heads, uniformHead, mean_map, mean_bind', mean_pure', setA]
theorem pull_head (a : Prog G RG (Shared P)) (f : Head P → Prog G RG γ) :
    (a >>= fun A => sample (uniformHead P A) >>= f).Same (sample (heads P) >>= fun K => a >>= fun A => f (setA A K)) :=
  (Prog.Same.right a fun A => by rw [uniformHead_eq]; exact Prog.Same.sample_map _ _ _).trans (pull _ _ _)

/-! ## The three programs -/
/-- The claim and the digits from the key k. -/
def fromKey (pk : Bytes) (k : Vec P.n6) (x : Input) : Hashing P (Option Bytes × Bytes) :=
  (fun σ => let w := dot P (inputVec P σ) k; (claimOf P w, digits P w)) <$> call (hashIn P pk x 0 [])
/-- The run on the hash alone, with the stream v at the point of A_7. -/
def keyed (D : Player P Prop) (K : Head P) (r : List Bool) (t : Blocks 1 P.bind) (k : Vec P.n6) (v : P.Stream) : PMF Prop :=
  lazy (fun _ => unif P.Stream) ((whole D K t r).via (hand call (fromKey (pkOf K t) k))) (pin (point7 K) v)
theorem law_hyb (D : Player P Prop) : (rom P).law ((hybrid P (J := Unit) 6 (fun _ _ s => s) fun _ _ U => U).run D ()) =
    (heads P).bind fun K => (repeatsLaw P).bind fun r => (idealSecrets P).bind fun S => (unif P.Stream).bind fun v =>
      keyed D K r (Binding.make (.draw _ _ _ P.q v) S).t S.k v := by
  have : ((hybrid P (J := Unit) 6 (fun _ _ s => s) fun _ _ U => U).run D ()).Same
      (sample (idealSecrets P) >>= fun S => sample (heads P) >>= fun K => sample (repeatsLaw P) >>= fun r =>
        shared P >>= fun A => call (point7 K) >>= fun σ => let t := (Binding.make (.draw _ _ _ P.q σ) S).t
          (play D ⟨setA A K, ⟨t, .draw _ _ _ P.q σ⟩, r⟩).via (hand call (fromKey (pkOf K t) S.k))) := by
    simp only [hybrid, run_eq, show ∀ U K : Head P, Head.mix 6 U K = U from fun _ _ => rfl, id_map', via_self, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine (pull _ _ _).trans (.right _ fun S => (pull_head (P := P) _ fun U => _).trans (.right _ fun K => ?_))
    exact (Prog.Same.right _ fun A => pull _ _ _).trans (pull _ _ _)
  rw [this.env_law]
  simp only [Env.law_sample_seq]
  rw [PMF.bind_comm]; refine congrArg _ (funext fun K => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun r => congrArg _ (funext fun S => ?_))
  refine (law_pin (point7 K) _).trans (congrArg _ (funext fun v => ?_))
  rw [lazy_pin, keyed, via_whole, via_self]; symm; exact lazy_pin (V := fun _ => P.Stream) (point7 K) v _ _

variable (P) in
def valued (x : Input) : Prog _ (Valued P) (Option Bytes × Bytes) :=
  (fun w => (claimOf P (lift P w), digits P (lift P w))) <$> call (R := Valued P) (.inr x)
theorem same_uniform (D : Player P Prop) : ((uniformCode P).run D ()).Same
    (sample (heads P) >>= fun K => sample (repeatsLaw P) >>= fun r => sample (uniformT P.q _ _) >>= fun t =>
      (whole D K t r).via (hand (fun p => call (R := Valued P) (.inl p)) (valued P))) := by
  simp only [uniformCode, uniformKey, run_eq, via_whole, left, via_bind, via_sample, via_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left]
  refine (pull_head (P := P) _ fun U => _).trans (.right _ fun K => ?_)
  refine ((pull _ _ _).trans (.right _ fun t => (Prog.Same.right _ fun A => pull _ _ _).trans (pull _ _ _))).trans ?_
  exact Prog.Same.sample_swap _ _ _

variable (S : Step6) [NeZero S.P.q]
abbrev Both := Two (fun _ : Bytes => S.P.Stream) S.rerand.Reply
def plant7 (z : S.rerand.I) (σ : S.P.Stream) : S.P.Stream := plantMat σ fun (_ : Fin 1) i l => -S.down (z.1 i l)
def last7 (z : S.rerand.I) : Blocks 1 S.P.bind := fun _ => liftVec fun i => S.down (z.2 i)
def planted (z : S.rerand.I) (K : Head S.P) (p : Bytes) : Prog _ (Both S) S.P.Stream := do
  let σ ← call (R := Both S) (.inl p)
  match inputOf S.P (pkOf K (last7 S z)) 0 (fun _ => []) p with
  | some x => plantVec σ <$> call (R := Both S) (.inr (.hash x))
  | none => pure (if p = point7 K then plant7 S z σ else σ)
theorem same_around (D : Player S.P Prop) (z : S.rerand.I) : (S.around.run D z).Same
    (sample (heads S.P) >>= fun K => sample (repeatsLaw S.P) >>= fun r =>
      (whole D K (last7 S z) r).via (hand (planted S z K) fun x => call (R := Both S) (.inr (.request x)))) := by
  have a (K) : (shared S.P).via (planted S z K) = left (shared S.P) := shared_congr fun d => by
    have : xofIn S.P 0 d ≠ point7 K := fun e => by cases (xofIn_inj.1 e).1
    simp only [planted, inputOf_xof (show (0 : Fin 256) ≠ 3 by decide), if_neg this]; exact bind_pure _
  have b (K) : planted S z K (point7 K) = plant7 S z <$> left (xof S.P 2 K.bytes) := by
    simp only [planted, point7, inputOf_xof (show (2 : Fin 256) ≠ 3 by decide), if_pos]; rfl
  unfold Step6.around; dsimp only; erw [run_eq]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine (pull_head (P := S.P) _ fun U => _).trans (.right _ fun K => ?_)
  refine ((Prog.Same.right _ fun A => pull _ _ _).trans (pull _ _ _)).trans (.right _ fun r => .of_eq ?_)
  erw [via_whole, a, b]
  simp only [bind_map_left]; rfl
end Vrf.Lattice.Secrecy
